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

def q11EdgeS005G016082P04U : Rat := ((-23525502880578304021 : Rat) / 168135417552297605000)
def q11EdgeS005G016082P04LogArgument : Rat := ((31529146445084291599248436596500704768441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082P04AtanArgument : Rat := ((-23525502880578304021 : Rat) / 175999139655000000000)
theorem q11EdgeS005G016082P04U_exact : q11EdgeS005G016082X - pinnedEdge 4 = q11EdgeS005G016082P04U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 32 - (24 : Int) * 168135417552297605000) * (168135417552297605000 : Int) = (-23525502880578304021 : Int) * 168135417552297605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X - pinnedEdge 4) = N3.frac (-23525502880578304021) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082P04U = N3.frac (-23525502880578304021) (168135417552297605000) := by simp only [q11EdgeS005G016082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-23525502880578304021 : Int) * 168135417552297605000 = (-23525502880578304021 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X - pinnedEdge 4) = q11EdgeS005G016082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082P04LogArgument_exact : q11EdgeS005G016082P04U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082P04LogArgument := by
  have hBridge1 : q11EdgeS005G016082P04U = N3.frac (-23525502880578304021) (168135417552297605000) := by simp only [q11EdgeS005G016082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23525502880578304021 : Int) * (-23525502880578304021 : Int) * (28269518635485465554585214488736025000000 : Int) = (553449285784098080223436596500704768441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P04U * q11EdgeS005G016082P04U) = N3.frac (553449285784098080223436596500704768441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04U ^ 2) = (q11EdgeS005G016082P04U * q11EdgeS005G016082P04U) := pow_two q11EdgeS005G016082P04U
  have hBridge8 : (q11EdgeS005G016082P04U ^ 2) = N3.frac (553449285784098080223436596500704768441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((553449285784098080223436596500704768441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (31529146445084291599248436596500704768441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082P04U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (31529146445084291599248436596500704768441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082P04LogArgument = N3.frac (31529146445084291599248436596500704768441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31529146445084291599248436596500704768441 : Int) * 28269518635485465554585214488736025000000 = (31529146445084291599248436596500704768441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082P04U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082P04AtanArgument_exact : q11EdgeS005G016082P04U / q11EdgeS005G016082Y = q11EdgeS005G016082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G016082P04U = N3.frac (-23525502880578304021) (168135417552297605000) := by simp only [q11EdgeS005G016082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23525502880578304021 : Int) * 33627083510459521 * (175999139655000000000 : Int) = (-23525502880578304021 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P04U / q11EdgeS005G016082Y) = N3.frac (-23525502880578304021) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082P04AtanArgument = N3.frac (-23525502880578304021) (175999139655000000000) := by simp only [q11EdgeS005G016082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-23525502880578304021 : Int) * 175999139655000000000 = (-23525502880578304021 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P04U / q11EdgeS005G016082Y) = q11EdgeS005G016082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082P04LogK : Int := 0
def q11EdgeS005G016082P04LogDown : Rat := ((1226291242423 : Rat) / 1099511627776)
def q11EdgeS005G016082P04LogUp : Rat := ((153286405303 : Rat) / 137438953472)
def q11EdgeS005G016082P04LogY : Rat := ((126779614647 : Rat) / 2325802870199)
theorem q11EdgeS005G016082P04LogK_exact : logRed q11EdgeS005G016082P04LogArgument = q11EdgeS005G016082P04LogK := by
  have hBridge1 : q11EdgeS005G016082P04LogArgument = N3.frac (31529146445084291599248436596500704768441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-12589046673746633088932173490390281758839 : Int) * 31529146445084291599248436596500704768441 + (14040631582680029576872775187491147786388 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082P04LogArgument.num = (31529146445084291599248436596500704768441 : Int) ∧ q11EdgeS005G016082P04LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (-12589046673746633088932173490390281758839) (14040631582680029576872775187491147786388) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 31529146445084291599248436596500704768441 := by decide +kernel
  have hInt6 : (31529146445084291599248436596500704768441 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 31529146445084291599248436596500704768441 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (31529146445084291599248436596500704768441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (31529146445084291599248436596500704768441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P04LogArgument / pow2z (0 : Int)) = N3.frac (31529146445084291599248436596500704768441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (31529146445084291599248436596500704768441 : Int) * 3 ≤ (4 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G016082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 28269518635485465554585214488736025000000 ≤ (31529146445084291599248436596500704768441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G016082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31529146445084291599248436596500704768441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G016082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G016082P04LogDown_exact : rdn (q11EdgeS005G016082P04LogArgument / pow2z q11EdgeS005G016082P04LogK) = q11EdgeS005G016082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P04LogArgument = N3.frac (31529146445084291599248436596500704768441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31529146445084291599248436596500704768441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (31529146445084291599248436596500704768441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P04LogArgument / pow2z q11EdgeS005G016082P04LogK) = N3.frac (31529146445084291599248436596500704768441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28269518635485465554585214488736025000000 : Nat) := by decide +kernel
  have hInt17 : (1226291242423 : Int) * 28269518635485465554585214488736025000000 ≤ (31529146445084291599248436596500704768441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (31529146445084291599248436596500704768441 : Int) * 1099511627776 < ((1226291242423 : Int)+1) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082P04LogArgument / pow2z q11EdgeS005G016082P04LogK)) = N3.frac (1226291242423) 1099511627776 := root129_rdn_cert (1226291242423 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P04LogDown = N3.frac (1226291242423) (1099511627776) := by simp only [q11EdgeS005G016082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1226291242423 : Int) * 1099511627776 = (1226291242423 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082P04LogArgument / pow2z q11EdgeS005G016082P04LogK)) = q11EdgeS005G016082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P04LogUp_exact : rup (q11EdgeS005G016082P04LogArgument / pow2z q11EdgeS005G016082P04LogK) = q11EdgeS005G016082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P04LogArgument = N3.frac (31529146445084291599248436596500704768441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31529146445084291599248436596500704768441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (31529146445084291599248436596500704768441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P04LogArgument / pow2z q11EdgeS005G016082P04LogK) = N3.frac (31529146445084291599248436596500704768441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28269518635485465554585214488736025000000 : Nat) := by decide +kernel
  have hInt17 : ((1226291242424 : Int)-1) * 28269518635485465554585214488736025000000 < (31529146445084291599248436596500704768441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (31529146445084291599248436596500704768441 : Int) * 1099511627776 ≤ (1226291242424 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082P04LogArgument / pow2z q11EdgeS005G016082P04LogK)) = N3.frac (1226291242424) 1099511627776 := root129_rup_cert (1226291242424 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P04LogUp = N3.frac (153286405303) (137438953472) := by simp only [q11EdgeS005G016082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1226291242424 : Int) * 137438953472 = (153286405303 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082P04LogArgument / pow2z q11EdgeS005G016082P04LogK)) = q11EdgeS005G016082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P04LogY_exact : logCoordinate q11EdgeS005G016082P04LogDown = q11EdgeS005G016082P04LogY := by
  have hBridge1 : q11EdgeS005G016082P04LogDown = N3.frac (1226291242423) (1099511627776) := by simp only [q11EdgeS005G016082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1226291242423 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (126779614647 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082P04LogDown - (1 : Rat)) = N3.frac (126779614647) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1226291242423 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2325802870199 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P04LogDown + (1 : Rat)) = N3.frac (2325802870199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (126779614647 : Int) * 1099511627776 * (2325802870199 : Int) = (126779614647 : Int) * 1099511627776 * (2325802870199 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082P04LogDown - (1 : Rat)) / (q11EdgeS005G016082P04LogDown + (1 : Rat))) = N3.frac (126779614647) (2325802870199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082P04LogDown = ((q11EdgeS005G016082P04LogDown - (1 : Rat)) / (q11EdgeS005G016082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082P04LogDown = N3.frac (126779614647) (2325802870199) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (126779614647 : Int) * 2325802870199 = (126779614647 : Int) * 2325802870199 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082P04LogDown = q11EdgeS005G016082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082P04LogH0 : Rat := ((254989567251828241525082275676216609224768512508685371908020978152354877326539978958757294454337133361664453356940561928551636 : Rat) / 254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055)
def q11EdgeS005G016082P04LogH1 : Rat := ((47176001061470332799785232303274394576662409111929616101547879022711549263714856097258381527991936727 : Rat) / 141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165)
def q11EdgeS005G016082P04LogH2 : Rat := ((1744829494482190788174536138946933537529311055479767526341390633767506904736 : Rat) / 8705627937834188089517411770713793010647657335963800122258214393745885834055)
def q11EdgeS005G016082P04LogH3 : Rat := ((322618482895563465195734802274089299739091887554455 : Rat) / 2253109681422046568210089763368590950808076446458477)
def q11EdgeS005G016082P04LogH4 : Rat := ((59647606537495347217707092 : Rat) / 535526540111564737787660499)
def q11EdgeS005G016082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P04LogP1 : Rat := ((16073070690041816934609 : Rat) / 5409358991025906442299601)
def q11EdgeS005G016082P04LogP2 : Rat := ((258343601407081329192020877676440093381982881 : Rat) / 29261164693792812574157009913877804555949044759201)
def q11EdgeS005G016082P04LogP3 : Rat := ((4152374967736004808169205631181632108325170501927718121793534428529 : Rat) / 158284144324257965263952941285705327466321042472069093131967534431743378801)
def q11EdgeS005G016082P04LogP4 : Rat := ((66741416387980914132381396588966562367570799865062723101369395551838994242006787377060161 : Rat) / 856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401)
def q11EdgeS005G016082P04LogP5 : Rat := ((1072739503557532620665394444275198267810868140200407838052341484422893151642423167663201977484461781379196012049 : Rat) / 4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001)
def q11EdgeS005G016082P04LogP6 : Rat := ((17242217872680586971608596204036276773835083028075543090443638497867661306439007291769192626408021349139170425655162237278846609103841 : Rat) / 25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601)
theorem q11EdgeS005G016082P04LogH6_exact : hsum (q11EdgeS005G016082P04LogY ^ 2) 6 0 = q11EdgeS005G016082P04LogH6 := by
  have hBridge1 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge8 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082P04LogH5_exact : hsum (q11EdgeS005G016082P04LogY ^ 2) 5 1 = q11EdgeS005G016082P04LogH5 := by
  have hBridge1 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge8 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16073070690041816934609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5409358991025906442299601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH6)) = q11EdgeS005G016082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 5 0 q11EdgeS005G016082P04LogH6 q11EdgeS005G016082P04LogH5 q11EdgeS005G016082P04LogH6_exact hBridge32
theorem q11EdgeS005G016082P04LogH4_exact : hsum (q11EdgeS005G016082P04LogY ^ 2) 4 2 = q11EdgeS005G016082P04LogH4 := by
  have hBridge1 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge8 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P04LogH4 = N3.frac (59647606537495347217707092) (535526540111564737787660499) := by simp only [q11EdgeS005G016082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59502948901284970865295611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16073070690041816934609 : Int) * (1 : Int) * (59502948901284970865295611 : Int) = (16073070690041816934609 : Int) * 5409358991025906442299601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH5) = N3.frac (16073070690041816934609) (59502948901284970865295611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59502948901284970865295611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (535526540111564737787660499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59502948901284970865295611 + (16073070690041816934609 : Int) * 9) * (535526540111564737787660499 : Int) = (59647606537495347217707092 : Int) * 9 * 59502948901284970865295611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH5)) = N3.frac (59647606537495347217707092) (535526540111564737787660499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (535526540111564737787660499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (535526540111564737787660499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59647606537495347217707092 : Int) * 535526540111564737787660499 = (59647606537495347217707092 : Int) * 535526540111564737787660499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH5)) = q11EdgeS005G016082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 4 1 q11EdgeS005G016082P04LogH5 q11EdgeS005G016082P04LogH4 q11EdgeS005G016082P04LogH5_exact hBridge32
theorem q11EdgeS005G016082P04LogH3_exact : hsum (q11EdgeS005G016082P04LogY ^ 2) 3 3 = q11EdgeS005G016082P04LogH3 := by
  have hBridge1 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge8 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P04LogH3 = N3.frac (322618482895563465195734802274089299739091887554455) (2253109681422046568210089763368590950808076446458477) := by simp only [q11EdgeS005G016082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P04LogH4 = N3.frac (59647606537495347217707092) (535526540111564737787660499) := by simp only [q11EdgeS005G016082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (535526540111564737787660499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (321872811631720938315727109052655850115439492351211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16073070690041816934609 : Int) * (59647606537495347217707092 : Int) * (321872811631720938315727109052655850115439492351211 : Int) = (106524466263218125715384745919064231950342171892 : Int) * 5409358991025906442299601 * 535526540111564737787660499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH4) = N3.frac (106524466263218125715384745919064231950342171892) (321872811631720938315727109052655850115439492351211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (321872811631720938315727109052655850115439492351211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2253109681422046568210089763368590950808076446458477 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 321872811631720938315727109052655850115439492351211 + (106524466263218125715384745919064231950342171892 : Int) * 7) * (2253109681422046568210089763368590950808076446458477 : Int) = (322618482895563465195734802274089299739091887554455 : Int) * 7 * 321872811631720938315727109052655850115439492351211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH4)) = N3.frac (322618482895563465195734802274089299739091887554455) (2253109681422046568210089763368590950808076446458477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2253109681422046568210089763368590950808076446458477 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2253109681422046568210089763368590950808076446458477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (322618482895563465195734802274089299739091887554455 : Int) * 2253109681422046568210089763368590950808076446458477 = (322618482895563465195734802274089299739091887554455 : Int) * 2253109681422046568210089763368590950808076446458477 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH4)) = q11EdgeS005G016082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 3 2 q11EdgeS005G016082P04LogH4 q11EdgeS005G016082P04LogH3 q11EdgeS005G016082P04LogH4_exact hBridge32
theorem q11EdgeS005G016082P04LogH2_exact : hsum (q11EdgeS005G016082P04LogY ^ 2) 2 4 = q11EdgeS005G016082P04LogH2 := by
  have hBridge1 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge8 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P04LogH2 = N3.frac (1744829494482190788174536138946933537529311055479767526341390633767506904736) (8705627937834188089517411770713793010647657335963800122258214393745885834055) := by simp only [q11EdgeS005G016082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P04LogH3 = N3.frac (322618482895563465195734802274089299739091887554455) (2253109681422046568210089763368590950808076446458477) := by simp only [q11EdgeS005G016082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2253109681422046568210089763368590950808076446458477 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1741125587566837617903482354142758602129531467192760024451642878749177166811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16073070690041816934609 : Int) * (322618482895563465195734802274089299739091887554455 : Int) * (1741125587566837617903482354142758602129531467192760024451642878749177166811 : Int) = (740781383070634054210756960834987079955917657401500377949551003665947585 : Int) * 5409358991025906442299601 * 2253109681422046568210089763368590950808076446458477 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH3) = N3.frac (740781383070634054210756960834987079955917657401500377949551003665947585) (1741125587566837617903482354142758602129531467192760024451642878749177166811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1741125587566837617903482354142758602129531467192760024451642878749177166811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8705627937834188089517411770713793010647657335963800122258214393745885834055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1741125587566837617903482354142758602129531467192760024451642878749177166811 + (740781383070634054210756960834987079955917657401500377949551003665947585 : Int) * 5) * (8705627937834188089517411770713793010647657335963800122258214393745885834055 : Int) = (1744829494482190788174536138946933537529311055479767526341390633767506904736 : Int) * 5 * 1741125587566837617903482354142758602129531467192760024451642878749177166811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH3)) = N3.frac (1744829494482190788174536138946933537529311055479767526341390633767506904736) (8705627937834188089517411770713793010647657335963800122258214393745885834055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8705627937834188089517411770713793010647657335963800122258214393745885834055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8705627937834188089517411770713793010647657335963800122258214393745885834055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1744829494482190788174536138946933537529311055479767526341390633767506904736 : Int) * 8705627937834188089517411770713793010647657335963800122258214393745885834055 = (1744829494482190788174536138946933537529311055479767526341390633767506904736 : Int) * 8705627937834188089517411770713793010647657335963800122258214393745885834055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH3)) = q11EdgeS005G016082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 2 3 q11EdgeS005G016082P04LogH3 q11EdgeS005G016082P04LogH2 q11EdgeS005G016082P04LogH3_exact hBridge32
theorem q11EdgeS005G016082P04LogH1_exact : hsum (q11EdgeS005G016082P04LogY ^ 2) 1 5 = q11EdgeS005G016082P04LogH1 := by
  have hBridge1 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge8 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P04LogH1 = N3.frac (47176001061470332799785232303274394576662409111929616101547879022711549263714856097258381527991936727) (141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165) := by simp only [q11EdgeS005G016082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P04LogH2 = N3.frac (1744829494482190788174536138946933537529311055479767526341390633767506904736) (8705627937834188089517411770713793010647657335963800122258214393745885834055) := by simp only [q11EdgeS005G016082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8705627937834188089517411770713793010647657335963800122258214393745885834055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47091866758049686257069420048121120931695484204530861858857440741893887526348774483184228624078712055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16073070690041816934609 : Int) * (1744829494482190788174536138946933537529311055479767526341390633767506904736 : Int) * (47091866758049686257069420048121120931695484204530861858857440741893887526348774483184228624078712055 : Int) = (28044767806882180905270751717757881655641635799584747563479426939220579122027204691384301304408224 : Int) * 5409358991025906442299601 * 8705627937834188089517411770713793010647657335963800122258214393745885834055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH2) = N3.frac (28044767806882180905270751717757881655641635799584747563479426939220579122027204691384301304408224) (47091866758049686257069420048121120931695484204530861858857440741893887526348774483184228624078712055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47091866758049686257069420048121120931695484204530861858857440741893887526348774483184228624078712055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47091866758049686257069420048121120931695484204530861858857440741893887526348774483184228624078712055 + (28044767806882180905270751717757881655641635799584747563479426939220579122027204691384301304408224 : Int) * 3) * (141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165 : Int) = (47176001061470332799785232303274394576662409111929616101547879022711549263714856097258381527991936727 : Int) * 3 * 47091866758049686257069420048121120931695484204530861858857440741893887526348774483184228624078712055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH2)) = N3.frac (47176001061470332799785232303274394576662409111929616101547879022711549263714856097258381527991936727) (141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47176001061470332799785232303274394576662409111929616101547879022711549263714856097258381527991936727 : Int) * 141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165 = (47176001061470332799785232303274394576662409111929616101547879022711549263714856097258381527991936727 : Int) * 141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH2)) = q11EdgeS005G016082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 1 4 q11EdgeS005G016082P04LogH2 q11EdgeS005G016082P04LogH1 q11EdgeS005G016082P04LogH2_exact hBridge32
theorem q11EdgeS005G016082P04LogH0_exact : hsum (q11EdgeS005G016082P04LogY ^ 2) 0 6 = q11EdgeS005G016082P04LogH0 := by
  have hBridge1 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge8 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P04LogH0 = N3.frac (254989567251828241525082275676216609224768512508685371908020978152354877326539978958757294454337133361664453356940561928551636) (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055) := by simp only [q11EdgeS005G016082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P04LogH1 = N3.frac (47176001061470332799785232303274394576662409111929616101547879022711549263714856097258381527991936727) (141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165) := by simp only [q11EdgeS005G016082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16073070690041816934609 : Int) * (47176001061470332799785232303274394576662409111929616101547879022711549263714856097258381527991936727 : Int) * (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 : Int) = (252754399978166816726758425041560983148705808578780399368014414823313249318627235245280442576081837149203814650397408161581 : Int) * 5409358991025906442299601 * 141275600274149058771208260144363362795086452613592585576572322225681662579046323449552685872236136165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH1) = N3.frac (252754399978166816726758425041560983148705808578780399368014414823313249318627235245280442576081837149203814650397408161581) (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 + (252754399978166816726758425041560983148705808578780399368014414823313249318627235245280442576081837149203814650397408161581 : Int) * 1) * (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 : Int) = (254989567251828241525082275676216609224768512508685371908020978152354877326539978958757294454337133361664453356940561928551636 : Int) * 1 * 254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH1)) = N3.frac (254989567251828241525082275676216609224768512508685371908020978152354877326539978958757294454337133361664453356940561928551636) (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (254989567251828241525082275676216609224768512508685371908020978152354877326539978958757294454337133361664453356940561928551636 : Int) * 254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 = (254989567251828241525082275676216609224768512508685371908020978152354877326539978958757294454337133361664453356940561928551636 : Int) * 254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P04LogY ^ 2) * q11EdgeS005G016082P04LogH1)) = q11EdgeS005G016082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 0 5 q11EdgeS005G016082P04LogH1 q11EdgeS005G016082P04LogH0 q11EdgeS005G016082P04LogH1_exact hBridge32
theorem q11EdgeS005G016082P04LogP0_exact : (q11EdgeS005G016082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P04LogP0 := by
  have hBridge1 : q11EdgeS005G016082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082P04LogP1_exact : (q11EdgeS005G016082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P04LogP1 := by
  have hBridge1 : q11EdgeS005G016082P04LogP1 = N3.frac (16073070690041816934609) (5409358991025906442299601) := by simp only [q11EdgeS005G016082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge10 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (16073070690041816934609 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 1 * 5409358991025906442299601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P04LogP0 * (q11EdgeS005G016082P04LogY ^ 2)) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16073070690041816934609 : Int) * 5409358991025906442299601 = (16073070690041816934609 : Int) * 5409358991025906442299601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P04LogP0 * (q11EdgeS005G016082P04LogY ^ 2)) = q11EdgeS005G016082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 0 q11EdgeS005G016082P04LogP0 q11EdgeS005G016082P04LogP1 q11EdgeS005G016082P04LogP0_exact hBridge19
theorem q11EdgeS005G016082P04LogP2_exact : (q11EdgeS005G016082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P04LogP2 := by
  have hBridge1 : q11EdgeS005G016082P04LogP2 = N3.frac (258343601407081329192020877676440093381982881) (29261164693792812574157009913877804555949044759201) := by simp only [q11EdgeS005G016082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P04LogP1 = N3.frac (16073070690041816934609) (5409358991025906442299601) := by simp only [q11EdgeS005G016082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge10 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge9.trans hBridge8
  have hInt11 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29261164693792812574157009913877804555949044759201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16073070690041816934609 : Int) * (16073070690041816934609 : Int) * (29261164693792812574157009913877804555949044759201 : Int) = (258343601407081329192020877676440093381982881 : Int) * 5409358991025906442299601 * 5409358991025906442299601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P04LogP1 * (q11EdgeS005G016082P04LogY ^ 2)) = N3.frac (258343601407081329192020877676440093381982881) (29261164693792812574157009913877804555949044759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29261164693792812574157009913877804555949044759201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29261164693792812574157009913877804555949044759201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (258343601407081329192020877676440093381982881 : Int) * 29261164693792812574157009913877804555949044759201 = (258343601407081329192020877676440093381982881 : Int) * 29261164693792812574157009913877804555949044759201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P04LogP1 * (q11EdgeS005G016082P04LogY ^ 2)) = q11EdgeS005G016082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 1 q11EdgeS005G016082P04LogP1 q11EdgeS005G016082P04LogP2 q11EdgeS005G016082P04LogP1_exact hBridge19
theorem q11EdgeS005G016082P04LogP3_exact : (q11EdgeS005G016082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P04LogP3 := by
  have hBridge1 : q11EdgeS005G016082P04LogP3 = N3.frac (4152374967736004808169205631181632108325170501927718121793534428529) (158284144324257965263952941285705327466321042472069093131967534431743378801) := by simp only [q11EdgeS005G016082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P04LogP2 = N3.frac (258343601407081329192020877676440093381982881) (29261164693792812574157009913877804555949044759201) := by simp only [q11EdgeS005G016082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge10 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge9.trans hBridge8
  have hInt11 : (29261164693792812574157009913877804555949044759201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (158284144324257965263952941285705327466321042472069093131967534431743378801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (258343601407081329192020877676440093381982881 : Int) * (16073070690041816934609 : Int) * (158284144324257965263952941285705327466321042472069093131967534431743378801 : Int) = (4152374967736004808169205631181632108325170501927718121793534428529 : Int) * 29261164693792812574157009913877804555949044759201 * 5409358991025906442299601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P04LogP2 * (q11EdgeS005G016082P04LogY ^ 2)) = N3.frac (4152374967736004808169205631181632108325170501927718121793534428529) (158284144324257965263952941285705327466321042472069093131967534431743378801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158284144324257965263952941285705327466321042472069093131967534431743378801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (158284144324257965263952941285705327466321042472069093131967534431743378801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4152374967736004808169205631181632108325170501927718121793534428529 : Int) * 158284144324257965263952941285705327466321042472069093131967534431743378801 = (4152374967736004808169205631181632108325170501927718121793534428529 : Int) * 158284144324257965263952941285705327466321042472069093131967534431743378801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P04LogP2 * (q11EdgeS005G016082P04LogY ^ 2)) = q11EdgeS005G016082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 2 q11EdgeS005G016082P04LogP2 q11EdgeS005G016082P04LogP3 q11EdgeS005G016082P04LogP2_exact hBridge19
theorem q11EdgeS005G016082P04LogP4_exact : (q11EdgeS005G016082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P04LogP4 := by
  have hBridge1 : q11EdgeS005G016082P04LogP4 = N3.frac (66741416387980914132381396588966562367570799865062723101369395551838994242006787377060161) (856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401) := by simp only [q11EdgeS005G016082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P04LogP3 = N3.frac (4152374967736004808169205631181632108325170501927718121793534428529) (158284144324257965263952941285705327466321042472069093131967534431743378801) := by simp only [q11EdgeS005G016082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge10 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge9.trans hBridge8
  have hInt11 : (158284144324257965263952941285705327466321042472069093131967534431743378801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4152374967736004808169205631181632108325170501927718121793534428529 : Int) * (16073070690041816934609 : Int) * (856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401 : Int) = (66741416387980914132381396588966562367570799865062723101369395551838994242006787377060161 : Int) * 158284144324257965263952941285705327466321042472069093131967534431743378801 * 5409358991025906442299601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P04LogP3 * (q11EdgeS005G016082P04LogY ^ 2)) = N3.frac (66741416387980914132381396588966562367570799865062723101369395551838994242006787377060161) (856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (66741416387980914132381396588966562367570799865062723101369395551838994242006787377060161 : Int) * 856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401 = (66741416387980914132381396588966562367570799865062723101369395551838994242006787377060161 : Int) * 856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P04LogP3 * (q11EdgeS005G016082P04LogY ^ 2)) = q11EdgeS005G016082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 3 q11EdgeS005G016082P04LogP3 q11EdgeS005G016082P04LogP4 q11EdgeS005G016082P04LogP3_exact hBridge19
theorem q11EdgeS005G016082P04LogP5_exact : (q11EdgeS005G016082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P04LogP5 := by
  have hBridge1 : q11EdgeS005G016082P04LogP5 = N3.frac (1072739503557532620665394444275198267810868140200407838052341484422893151642423167663201977484461781379196012049) (4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001) := by simp only [q11EdgeS005G016082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P04LogP4 = N3.frac (66741416387980914132381396588966562367570799865062723101369395551838994242006787377060161) (856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401) := by simp only [q11EdgeS005G016082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge10 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge9.trans hBridge8
  have hInt11 : (856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (66741416387980914132381396588966562367570799865062723101369395551838994242006787377060161 : Int) * (16073070690041816934609 : Int) * (4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001 : Int) = (1072739503557532620665394444275198267810868140200407838052341484422893151642423167663201977484461781379196012049 : Int) * 856215759237267022855807637238565835121736076446015670161044377125343409569977717876076884074158401 * 5409358991025906442299601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P04LogP4 * (q11EdgeS005G016082P04LogY ^ 2)) = N3.frac (1072739503557532620665394444275198267810868140200407838052341484422893151642423167663201977484461781379196012049) (4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1072739503557532620665394444275198267810868140200407838052341484422893151642423167663201977484461781379196012049 : Int) * 4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001 = (1072739503557532620665394444275198267810868140200407838052341484422893151642423167663201977484461781379196012049 : Int) * 4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P04LogP4 * (q11EdgeS005G016082P04LogY ^ 2)) = q11EdgeS005G016082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 4 q11EdgeS005G016082P04LogP4 q11EdgeS005G016082P04LogP5 q11EdgeS005G016082P04LogP4_exact hBridge19
theorem q11EdgeS005G016082P04LogP6_exact : (q11EdgeS005G016082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P04LogP6 := by
  have hBridge1 : q11EdgeS005G016082P04LogP6 = N3.frac (17242217872680586971608596204036276773835083028075543090443638497867661306439007291769192626408021349139170425655162237278846609103841) (25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601) := by simp only [q11EdgeS005G016082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P04LogP5 = N3.frac (1072739503557532620665394444275198267810868140200407838052341484422893151642423167663201977484461781379196012049) (4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001) := by simp only [q11EdgeS005G016082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge10 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge9.trans hBridge8
  have hInt11 : (4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1072739503557532620665394444275198267810868140200407838052341484422893151642423167663201977484461781379196012049 : Int) * (16073070690041816934609 : Int) * (25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601 : Int) = (17242217872680586971608596204036276773835083028075543090443638497867661306439007291769192626408021349139170425655162237278846609103841 : Int) * 4631578415488183176515554859112273604393087394547392572884599340682392074131297304063854800213837300445731809859821173098001 * 5409358991025906442299601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P04LogP5 * (q11EdgeS005G016082P04LogY ^ 2)) = N3.frac (17242217872680586971608596204036276773835083028075543090443638497867661306439007291769192626408021349139170425655162237278846609103841) (25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17242217872680586971608596204036276773835083028075543090443638497867661306439007291769192626408021349139170425655162237278846609103841 : Int) * 25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601 = (17242217872680586971608596204036276773835083028075543090443638497867661306439007291769192626408021349139170425655162237278846609103841 : Int) * 25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P04LogP5 * (q11EdgeS005G016082P04LogY ^ 2)) = q11EdgeS005G016082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04LogY ^ 2) 5 q11EdgeS005G016082P04LogP5 q11EdgeS005G016082P04LogP6 q11EdgeS005G016082P04LogP5_exact hBridge19
def q11EdgeS005G016082P04LogPositive : QI := ⟨((7499236775 : Rat) / 68719476736), ((119987788401 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P04LogPositive_exact : logPos q11EdgeS005G016082P04LogArgument q11EdgeS005G016082P04LogK = q11EdgeS005G016082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082P04LogArgument q11EdgeS005G016082P04LogK q11EdgeS005G016082P04LogDown q11EdgeS005G016082P04LogUp q11EdgeS005G016082P04LogY q11EdgeS005G016082P04LogH0 q11EdgeS005G016082P04LogP6 q11EdgeS005G016082P04LogPositive
    q11EdgeS005G016082P04LogDown_exact q11EdgeS005G016082P04LogUp_exact q11EdgeS005G016082P04LogY_exact q11EdgeS005G016082P04LogH0_exact q11EdgeS005G016082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P04LogDown = N3.frac (1226291242423) (1099511627776) := by simp only [q11EdgeS005G016082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P04LogUp = N3.frac (153286405303) (137438953472) := by simp only [q11EdgeS005G016082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P04LogY = N3.frac (126779614647) (2325802870199) := by simp only [q11EdgeS005G016082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082P04LogH0 = N3.frac (254989567251828241525082275676216609224768512508685371908020978152354877326539978958757294454337133361664453356940561928551636) (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055) := by simp only [q11EdgeS005G016082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P04LogP6 = N3.frac (17242217872680586971608596204036276773835083028075543090443638497867661306439007291769192626408021349139170425655162237278846609103841) (25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601) := by simp only [q11EdgeS005G016082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1226291242423 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2325802870199 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2325802870199 ≤ (126779614647 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G016082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (126779614647 : Int) * (254989567251828241525082275676216609224768512508685371908020978152354877326539978958757294454337133361664453356940561928551636 : Int) * (592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945 : Int) = (32327479075192075266781574495200563060417137423630530691064778738547557403049696118230738096921171905414467079110829984185415558921412492 : Int) * 2325802870199 * 254736812851850074708355517251175048241619806700106591508652963737531564077221351723512014011761051524515249542290164520390055 := by decide +kernel
  have hBridge21 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogH0) = N3.frac (32327479075192075266781574495200563060417137423630530691064778738547557403049696118230738096921171905414467079110829984185415558921412492) (592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (32327479075192075266781574495200563060417137423630530691064778738547557403049696118230738096921171905414467079110829984185415558921412492 : Int) * (592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945 : Int) = (64654958150384150533563148990401126120834274847261061382129557477095114806099392236461476193842343810828934158221659968370831117842824984 : Int) * 1 * 592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogH0)) = N3.frac (64654958150384150533563148990401126120834274847261061382129557477095114806099392236461476193842343810828934158221659968370831117842824984) (592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (58270363556744549541971545915582778348251178543444604750612479488345821831243657111743931916878541530652541551128196658378739847857014923641297028912344378192599 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (126779614647 : Int) * (17242217872680586971608596204036276773835083028075543090443638497867661306439007291769192626408021349139170425655162237278846609103841 : Int) * (58270363556744549541971545915582778348251178543444604750612479488345821831243657111743931916878541530652541551128196658378739847857014923641297028912344378192599 : Int) = (2185961737558060925178306556460346155395448198628667235011687957032236031633449924259721336042322782433613071737820430948478550986807603987559127 : Int) * 2325802870199 * 25053870344462525039116278772499166652298371434908939137677476767387428649330697063989401303449526946050283998860225906680369214794038606503776197601 := by decide +kernel
  have hBridge31 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) = N3.frac (2185961737558060925178306556460346155395448198628667235011687957032236031633449924259721336042322782433613071737820430948478550986807603987559127) (58270363556744549541971545915582778348251178543444604750612479488345821831243657111743931916878541530652541551128196658378739847857014923641297028912344378192599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2325802870199 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (126779614647 : Int) * (126779614647 : Int) * (5409358991025906442299601 : Int) = (16073070690041816934609 : Int) * 2325802870199 * 2325802870199 := by decide +kernel
  have hBridge36 : (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) = N3.frac (16073070690041816934609) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G016082P04LogY ^ 2) = (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogY) := pow_two q11EdgeS005G016082P04LogY
  have hBridge38 : (q11EdgeS005G016082P04LogY ^ 2) = N3.frac (16073070690041816934609) (5409358991025906442299601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5409358991025906442299601 - (16073070690041816934609 : Int) * 1) * (5409358991025906442299601 : Int) = (5393285920335864625364992 : Int) * 1 * 5409358991025906442299601 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2)) = N3.frac (5393285920335864625364992) (5409358991025906442299601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (58270363556744549541971545915582778348251178543444604750612479488345821831243657111743931916878541530652541551128196658378739847857014923641297028912344378192599 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5409358991025906442299601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (58097222215203753625720531344334534345316115164276749198668713397682243281635071694299689827074748552848302004093994405130835442989881011952520215623037152657408 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5393285920335864625364992 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2185961737558060925178306556460346155395448198628667235011687957032236031633449924259721336042322782433613071737820430948478550986807603987559127 : Int) * 5409358991025906442299601 * (58097222215203753625720531344334534345316115164276749198668713397682243281635071694299689827074748552848302004093994405130835442989881011952520215623037152657408 : Int) = (2185961737558060925178306556460346155395448198628667235011687957032236031633449924259721336042322782433613071737820430948478550986807603987559127 : Int) * 58270363556744549541971545915582778348251178543444604750612479488345821831243657111743931916878541530652541551128196658378739847857014923641297028912344378192599 * (5393285920335864625364992 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) / ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2))) = N3.frac (2185961737558060925178306556460346155395448198628667235011687957032236031633449924259721336042322782433613071737820430948478550986807603987559127) (58097222215203753625720531344334534345316115164276749198668713397682243281635071694299689827074748552848302004093994405130835442989881011952520215623037152657408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (58097222215203753625720531344334534345316115164276749198668713397682243281635071694299689827074748552848302004093994405130835442989881011952520215623037152657408 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (29048611107601876812860265672167267172658057582138374599334356698841121640817535847149844913537374276424151002046997202565417721494940505976260107811518576328704 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2185961737558060925178306556460346155395448198628667235011687957032236031633449924259721336042322782433613071737820430948478550986807603987559127 : Int) * (29048611107601876812860265672167267172658057582138374599334356698841121640817535847149844913537374276424151002046997202565417721494940505976260107811518576328704 : Int) = (2185961737558060925178306556460346155395448198628667235011687957032236031633449924259721336042322782433613071737820430948478550986807603987559127 : Int) * 1 * 58097222215203753625720531344334534345316115164276749198668713397682243281635071694299689827074748552848302004093994405130835442989881011952520215623037152657408 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) / ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2)))) = N3.frac (2185961737558060925178306556460346155395448198628667235011687957032236031633449924259721336042322782433613071737820430948478550986807603987559127) (29048611107601876812860265672167267172658057582138374599334356698841121640817535847149844913537374276424151002046997202565417721494940505976260107811518576328704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G016082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G016082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G016082P04LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G016082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((153286405303 : Int) * 1099511627776 - (1226291242423 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G016082P04LogUp - q11EdgeS005G016082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1226291242423 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1226291242423 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1226291242423 : Int) = (1 : Int) * 1099511627776 * (1226291242423 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G016082P04LogUp - q11EdgeS005G016082P04LogDown) / q11EdgeS005G016082P04LogDown) = N3.frac (1) (1226291242423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (29048611107601876812860265672167267172658057582138374599334356698841121640817535847149844913537374276424151002046997202565417721494940505976260107811518576328704 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((64654958150384150533563148990401126120834274847261061382129557477095114806099392236461476193842343810828934158221659968370831117842824984 : Int) * 29048611107601876812860265672167267172658057582138374599334356698841121640817535847149844913537374276424151002046997202565417721494940505976260107811518576328704 - (2185961737558060925178306556460346155395448198628667235011687957032236031633449924259721336042322782433613071737820430948478550986807603987559127 : Int) * 592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945) * (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) = (174351337736185577252601748152107293933472493124761167825505522553457194369145418494931965364354154702678851350362949455703520237372092798049517172359520372528079 : Int) * 592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945 * 29048611107601876812860265672167267172658057582138374599334356698841121640817535847149844913537374276424151002046997202565417721494940505976260107811518576328704 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) / ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2))))) = N3.frac (174351337736185577252601748152107293933472493124761167825505522553457194369145418494931965364354154702678851350362949455703520237372092798049517172359520372528079) (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G016082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((174351337736185577252601748152107293933472493124761167825505522553457194369145418494931965364354154702678851350362949455703520237372092798049517172359520372528079 : Int) * 1 + (0 : Int) * 1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720) * (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) = (174351337736185577252601748152107293933472493124761167825505522553457194369145418494931965364354154702678851350362949455703520237372092798049517172359520372528079 : Int) * 1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) / ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2))))) + ((q11EdgeS005G016082P04LogK : Rat) * L2.lo)) = N3.frac (174351337736185577252601748152107293933472493124761167825505522553457194369145418494931965364354154702678851350362949455703520237372092798049517172359520372528079) (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (29048611107601876812860265672167267172658057582138374599334356698841121640817535847149844913537374276424151002046997202565417721494940505976260107811518576328704 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((64654958150384150533563148990401126120834274847261061382129557477095114806099392236461476193842343810828934158221659968370831117842824984 : Int) * 29048611107601876812860265672167267172658057582138374599334356698841121640817535847149844913537374276424151002046997202565417721494940505976260107811518576328704 + (2185961737558060925178306556460346155395448198628667235011687957032236031633449924259721336042322782433613071737820430948478550986807603987559127 : Int) * 592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945) * (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) = (174351337736185817708392879538809063547193703762838261324807371706853045654820692040895445043845823272025816005869017153141411397619497130690125721195959004032049 : Int) * 592467610476178414323925839870080186005731634472035481370063904604978778230159102715190737661012958178275891997603185673211106178015470945 * 29048611107601876812860265672167267172658057582138374599334356698841121640817535847149844913537374276424151002046997202565417721494940505976260107811518576328704 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) / ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2))))) = N3.frac (174351337736185817708392879538809063547193703762838261324807371706853045654820692040895445043845823272025816005869017153141411397619497130690125721195959004032049) (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1226291242423 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((174351337736185817708392879538809063547193703762838261324807371706853045654820692040895445043845823272025816005869017153141411397619497130690125721195959004032049 : Int) * 1226291242423 + (1 : Int) * 1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720) * (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) = (174351337737488667761991319616419252056670223334187875014975701239799499027599417238347000938649509170601773094948267428364417499559648142191468442164055369968689 : Int) * 1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 * 1226291242423 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) / ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2))))) + ((q11EdgeS005G016082P04LogUp - q11EdgeS005G016082P04LogDown) / q11EdgeS005G016082P04LogDown)) = N3.frac (174351337737488667761991319616419252056670223334187875014975701239799499027599417238347000938649509170601773094948267428364417499559648142191468442164055369968689) (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G016082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((174351337737488667761991319616419252056670223334187875014975701239799499027599417238347000938649509170601773094948267428364417499559648142191468442164055369968689 : Int) * 1 + (0 : Int) * 1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720) * (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Int) = (174351337737488667761991319616419252056670223334187875014975701239799499027599417238347000938649509170601773094948267428364417499559648142191468442164055369968689 : Int) * 1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) / ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2))))) + ((q11EdgeS005G016082P04LogUp - q11EdgeS005G016082P04LogDown) / q11EdgeS005G016082P04LogDown)) + ((q11EdgeS005G016082P04LogK : Rat) * L2.hi)) = N3.frac (174351337737488667761991319616419252056670223334187875014975701239799499027599417238347000938649509170601773094948267428364417499559648142191468442164055369968689) (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Nat) := by decide +kernel
  have hInt113 : (119987788400 : Int) * 1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 ≤ (174351337736185577252601748152107293933472493124761167825505522553457194369145418494931965364354154702678851350362949455703520237372092798049517172359520372528079 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (174351337736185577252601748152107293933472493124761167825505522553457194369145418494931965364354154702678851350362949455703520237372092798049517172359520372528079 : Int) * 1099511627776 < ((119987788400 : Int)+1) * 1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) / ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2))))) + ((q11EdgeS005G016082P04LogK : Rat) * L2.lo))) = N3.frac (119987788400) 1099511627776 := root129_rdn_cert (119987788400 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 : Nat) := by decide +kernel
  have hInt117 : ((119987788401 : Int)-1) * 1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 < (174351337737488667761991319616419252056670223334187875014975701239799499027599417238347000938649509170601773094948267428364417499559648142191468442164055369968689 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (174351337737488667761991319616419252056670223334187875014975701239799499027599417238347000938649509170601773094948267428364417499559648142191468442164055369968689 : Int) * 1099511627776 ≤ (119987788401 : Int) * 1597673610918103224707314611969199694496193167017610602963389618436261690244964471593241470244555585203328305112584846141097974682221727828694305929633521698078720 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) / ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2))))) + ((q11EdgeS005G016082P04LogUp - q11EdgeS005G016082P04LogDown) / q11EdgeS005G016082P04LogDown)) + ((q11EdgeS005G016082P04LogK : Rat) * L2.hi))) = N3.frac (119987788401) 1099511627776 := root129_rup_cert (119987788401 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G016082P04LogPositive.lo = N3.frac (7499236775) (68719476736) := by simp only [q11EdgeS005G016082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G016082P04LogPositive.hi = N3.frac (119987788401) (1099511627776) := by simp only [q11EdgeS005G016082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (119987788400 : Int) * 68719476736 = (7499236775 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) / ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2))))) + ((q11EdgeS005G016082P04LogK : Rat) * L2.lo))) = q11EdgeS005G016082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (119987788401 : Int) * 1099511627776 = (119987788401 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P04LogY * q11EdgeS005G016082P04LogP6) / ((1 : Rat) - (q11EdgeS005G016082P04LogY ^ 2))))) + ((q11EdgeS005G016082P04LogUp - q11EdgeS005G016082P04LogDown) / q11EdgeS005G016082P04LogDown)) + ((q11EdgeS005G016082P04LogK : Rat) * L2.hi))) = q11EdgeS005G016082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G016082P04LogValue : QI := ⟨((7499236775 : Rat) / 68719476736), ((119987788401 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P04LogValue_exact : logI q11EdgeS005G016082P04LogArgument = q11EdgeS005G016082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082P04LogArgument q11EdgeS005G016082P04LogK q11EdgeS005G016082P04LogPositive q11EdgeS005G016082P04LogValue q11EdgeS005G016082P04LogK_exact q11EdgeS005G016082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P04LogArgument = N3.frac (31529146445084291599248436596500704768441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (31529146445084291599248436596500704768441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P04LogPositive.lo = N3.frac (7499236775) (68719476736) := by simp only [q11EdgeS005G016082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082P04LogPositive.hi = N3.frac (119987788401) (1099511627776) := by simp only [q11EdgeS005G016082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082P04LogValue.lo = N3.frac (7499236775) (68719476736) := by simp only [q11EdgeS005G016082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082P04LogValue.hi = N3.frac (119987788401) (1099511627776) := by simp only [q11EdgeS005G016082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7499236775 : Int) * 68719476736 = (7499236775 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082P04LogPositive.lo = q11EdgeS005G016082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (119987788401 : Int) * 1099511627776 = (119987788401 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082P04LogPositive.hi = q11EdgeS005G016082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082P04AtanMagnitude : Rat := ((23525502880578304021 : Rat) / 175999139655000000000)
def q11EdgeS005G016082P04AtanReduced : Rat := ((23525502880578304021 : Rat) / 175999139655000000000)
def q11EdgeS005G016082P04AtanRatio : Rat := ((-81897128132686783916 : Rat) / 727522061500578304021)
def q11EdgeS005G016082P04AtanDown : Rat := ((-123771978101 : Rat) / 1099511627776)
def q11EdgeS005G016082P04AtanUp : Rat := ((-30942994525 : Rat) / 274877906944)
def q11EdgeS005G016082P04AtanIndex : Nat := 1
theorem q11EdgeS005G016082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082P04AtanArgument = q11EdgeS005G016082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082P04AtanArgument = N3.frac (-23525502880578304021) (175999139655000000000) := by simp only [q11EdgeS005G016082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-23525502880578304021 : Int) * 1 < (0 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G016082P04AtanArgument) = N3.frac (23525502880578304021) (175999139655000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-23525502880578304021) (175999139655000000000))
  have hBridge8 : q11EdgeS005G016082P04AtanMagnitude = N3.frac (23525502880578304021) (175999139655000000000) := by simp only [q11EdgeS005G016082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23525502880578304021 : Int) * 175999139655000000000 = (23525502880578304021 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G016082P04AtanArgument) = q11EdgeS005G016082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G016082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082P04AtanMagnitude = q11EdgeS005G016082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G016082P04AtanMagnitude = N3.frac (23525502880578304021) (175999139655000000000) := by simp only [q11EdgeS005G016082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (23525502880578304021 : Int) * 1 ≤ (1 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P04AtanReduced = N3.frac (23525502880578304021) (175999139655000000000) := by simp only [q11EdgeS005G016082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23525502880578304021 : Int) * 175999139655000000000 = (23525502880578304021 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P04AtanMagnitude = q11EdgeS005G016082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P04AtanIndex_exact : atIdx q11EdgeS005G016082P04AtanReduced = q11EdgeS005G016082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G016082P04AtanReduced = N3.frac (23525502880578304021) (175999139655000000000) := by simp only [q11EdgeS005G016082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 175999139655000000000 ≤ (23525502880578304021 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (23525502880578304021 : Int) * 8 < (3 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G016082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G016082P04AtanIndex]
theorem q11EdgeS005G016082P04AtanRatio_exact : (q11EdgeS005G016082P04AtanReduced - (q11EdgeS005G016082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082P04AtanReduced * ((q11EdgeS005G016082P04AtanIndex : Rat) / 4)) = q11EdgeS005G016082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G016082P04AtanReduced = N3.frac (23525502880578304021) (175999139655000000000) := by simp only [q11EdgeS005G016082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G016082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G016082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((23525502880578304021 : Int) * 4 - (1 : Int) * 175999139655000000000) * (175999139655000000000 : Int) = (-20474282033171695979 : Int) * 175999139655000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082P04AtanReduced - ((q11EdgeS005G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-20474282033171695979) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (703996558620000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23525502880578304021 : Int) * (1 : Int) * (703996558620000000000 : Int) = (23525502880578304021 : Int) * 175999139655000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P04AtanReduced * ((q11EdgeS005G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (23525502880578304021) (703996558620000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (703996558620000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (703996558620000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 703996558620000000000 + (23525502880578304021 : Int) * 1) * (703996558620000000000 : Int) = (727522061500578304021 : Int) * 1 * 703996558620000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082P04AtanReduced * ((q11EdgeS005G016082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (727522061500578304021) (703996558620000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (703996558620000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (727522061500578304021 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (727522061500578304021 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-20474282033171695979 : Int) * 703996558620000000000 * (727522061500578304021 : Int) = (-81897128132686783916 : Int) * 175999139655000000000 * (727522061500578304021 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082P04AtanReduced - ((q11EdgeS005G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P04AtanReduced * ((q11EdgeS005G016082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-81897128132686783916) (727522061500578304021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082P04AtanRatio = N3.frac (-81897128132686783916) (727522061500578304021) := by simp only [q11EdgeS005G016082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (727522061500578304021 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (727522061500578304021 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-81897128132686783916 : Int) * 727522061500578304021 = (-81897128132686783916 : Int) * 727522061500578304021 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082P04AtanReduced - ((q11EdgeS005G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P04AtanReduced * ((q11EdgeS005G016082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082P04AtanDown_exact : rdn q11EdgeS005G016082P04AtanRatio = q11EdgeS005G016082P04AtanDown := by
  have hBridge1 : q11EdgeS005G016082P04AtanRatio = N3.frac (-81897128132686783916) (727522061500578304021) := by simp only [q11EdgeS005G016082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (727522061500578304021 : Nat) := by decide +kernel
  have hInt3 : (-123771978101 : Int) * 727522061500578304021 ≤ (-81897128132686783916 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-81897128132686783916 : Int) * 1099511627776 < ((-123771978101 : Int)+1) * 727522061500578304021 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082P04AtanRatio) = N3.frac (-123771978101) 1099511627776 := root129_rdn_cert (-123771978101 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-123771978101 : Int) * 1099511627776 = (-123771978101 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082P04AtanRatio) = q11EdgeS005G016082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082P04AtanUp_exact : rup q11EdgeS005G016082P04AtanRatio = q11EdgeS005G016082P04AtanUp := by
  have hBridge1 : q11EdgeS005G016082P04AtanRatio = N3.frac (-81897128132686783916) (727522061500578304021) := by simp only [q11EdgeS005G016082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (727522061500578304021 : Nat) := by decide +kernel
  have hInt3 : ((-123771978100 : Int)-1) * 727522061500578304021 < (-81897128132686783916 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-81897128132686783916 : Int) * 1099511627776 ≤ (-123771978100 : Int) * 727522061500578304021 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082P04AtanRatio) = N3.frac (-123771978100) 1099511627776 := root129_rup_cert (-123771978100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P04AtanUp = N3.frac (-30942994525) (274877906944) := by simp only [q11EdgeS005G016082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-123771978100 : Int) * 274877906944 = (-30942994525 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082P04AtanRatio) = q11EdgeS005G016082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082P04AtanH0 : Rat := ((8909986399783456864972655397232680262856622598501196112669176757509463225532669980195137786015436990232197286989970769529853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G016082P04AtanH1 : Rat := ((2448475571144895334692578305477377116486076386707946030718995549101080445621780846581061089422058587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G016082P04AtanH2 : Rat := ((1213450323681638407916945455108933138905842433809207397180916005578212030093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G016082P04AtanH3 : Rat := ((143277396437970384633731999725920983606190998897935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G016082P04AtanH4 : Rat := ((13160308492693611109672127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G016082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P04AtanP1 : Rat := ((15319502563034423566201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G016082P04AtanP2 : Rat := ((234687158778818272790288824328235994629572401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G016082P04AtanP3 : Rat := ((3595290530423373249068810054936613057330762123828245929018146018601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G016082P04AtanP4 : Rat := ((55078062495674258685801130393558667178848281241167883379711188988757530070764596100904801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G016082P04AtanP5 : Rat := ((843768519569451965680798086892421475008053523825824620265011070993124895839042718418599118827071485893222231001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G016082P04AtanP6 : Rat := ((12926113998151980566244093125791850024640771824901035633223908445911660091951652705947993024198812830722060272914002328649067837997201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G016082P04AtanH6_exact : hsum (-q11EdgeS005G016082P04AtanDown ^ 2) 6 0 = q11EdgeS005G016082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge8 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (-15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082P04AtanH5_exact : hsum (-q11EdgeS005G016082P04AtanDown ^ 2) 5 1 = q11EdgeS005G016082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge8 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (-15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-15319502563034423566201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH6)) = q11EdgeS005G016082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P04AtanDown ^ 2) 5 0 q11EdgeS005G016082P04AtanH6 q11EdgeS005G016082P04AtanH5 q11EdgeS005G016082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7751096dc1dd32b6 : q11EdgeS005G016082P04AtanH4 = N3.frac (13160308492693611109672127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanH4_exact : hsum (-q11EdgeS005G016082P04AtanDown ^ 2) 4 2 = q11EdgeS005G016082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge8 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (-15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P04AtanH4 = N3.frac (13160308492693611109672127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7751096dc1dd32b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15319502563034423566201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15319502563034423566201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH5) = N3.frac (-15319502563034423566201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15319502563034423566201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13160308492693611109672127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH5)) = N3.frac (13160308492693611109672127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13160308492693611109672127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13160308492693611109672127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH5)) = q11EdgeS005G016082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P04AtanDown ^ 2) 4 1 q11EdgeS005G016082P04AtanH5 q11EdgeS005G016082P04AtanH4 q11EdgeS005G016082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0f29c1c3f25c3cc0 : q11EdgeS005G016082P04AtanH3 = N3.frac (143277396437970384633731999725920983606190998897935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanH3_exact : hsum (-q11EdgeS005G016082P04AtanDown ^ 2) 3 3 = q11EdgeS005G016082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge8 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (-15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P04AtanH3 = N3.frac (143277396437970384633731999725920983606190998897935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f29c1c3f25c3cc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P04AtanH4 = N3.frac (13160308492693611109672127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7751096dc1dd32b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15319502563034423566201 : Int) * (13160308492693611109672127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-201609379684143466918971244713005048535188979527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH4) = N3.frac (-201609379684143466918971244713005048535188979527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-201609379684143466918971244713005048535188979527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143277396437970384633731999725920983606190998897935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH4)) = N3.frac (143277396437970384633731999725920983606190998897935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143277396437970384633731999725920983606190998897935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143277396437970384633731999725920983606190998897935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH4)) = q11EdgeS005G016082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P04AtanDown ^ 2) 3 2 q11EdgeS005G016082P04AtanH4 q11EdgeS005G016082P04AtanH3 q11EdgeS005G016082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_437d375b726df6bb : q11EdgeS005G016082P04AtanH2 = N3.frac (1213450323681638407916945455108933138905842433809207397180916005578212030093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanH2_exact : hsum (-q11EdgeS005G016082P04AtanDown ^ 2) 2 4 = q11EdgeS005G016082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge8 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (-15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P04AtanH2 = N3.frac (1213450323681638407916945455108933138905842433809207397180916005578212030093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_437d375b726df6bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P04AtanH3 = N3.frac (143277396437970384633731999725920983606190998897935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f29c1c3f25c3cc0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15319502563034423566201 : Int) * (143277396437970384633731999725920983606190998897935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2194938441956386496855942581181878512520781345119308159471418383514694935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH3) = N3.frac (-2194938441956386496855942581181878512520781345119308159471418383514694935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2194938441956386496855942581181878512520781345119308159471418383514694935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213450323681638407916945455108933138905842433809207397180916005578212030093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH3)) = N3.frac (1213450323681638407916945455108933138905842433809207397180916005578212030093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213450323681638407916945455108933138905842433809207397180916005578212030093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213450323681638407916945455108933138905842433809207397180916005578212030093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH3)) = q11EdgeS005G016082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P04AtanDown ^ 2) 2 3 q11EdgeS005G016082P04AtanH3 q11EdgeS005G016082P04AtanH2 q11EdgeS005G016082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_177c391b6c9bce13 : q11EdgeS005G016082P04AtanH1 = N3.frac (2448475571144895334692578305477377116486076386707946030718995549101080445621780846581061089422058587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanH1_exact : hsum (-q11EdgeS005G016082P04AtanDown ^ 2) 1 5 = q11EdgeS005G016082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge8 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (-15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P04AtanH1 = N3.frac (2448475571144895334692578305477377116486076386707946030718995549101080445621780846581061089422058587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_177c391b6c9bce13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P04AtanH2 = N3.frac (1213450323681638407916945455108933138905842433809207397180916005578212030093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_437d375b726df6bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15319502563034423566201 : Int) * (1213450323681638407916945455108933138905842433809207397180916005578212030093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18589455343755810473671765148455575880047336613987918569837507933583337654858988695460120989686693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH2) = N3.frac (-18589455343755810473671765148455575880047336613987918569837507933583337654858988695460120989686693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18589455343755810473671765148455575880047336613987918569837507933583337654858988695460120989686693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448475571144895334692578305477377116486076386707946030718995549101080445621780846581061089422058587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH2)) = N3.frac (2448475571144895334692578305477377116486076386707946030718995549101080445621780846581061089422058587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448475571144895334692578305477377116486076386707946030718995549101080445621780846581061089422058587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448475571144895334692578305477377116486076386707946030718995549101080445621780846581061089422058587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH2)) = q11EdgeS005G016082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P04AtanDown ^ 2) 1 4 q11EdgeS005G016082P04AtanH2 q11EdgeS005G016082P04AtanH1 q11EdgeS005G016082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9ad95dcf850bab7d : q11EdgeS005G016082P04AtanH0 = N3.frac (8909986399783456864972655397232680262856622598501196112669176757509463225532669980195137786015436990232197286989970769529853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanH0_exact : hsum (-q11EdgeS005G016082P04AtanDown ^ 2) 0 6 = q11EdgeS005G016082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge8 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (-15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P04AtanH0 = N3.frac (8909986399783456864972655397232680262856622598501196112669176757509463225532669980195137786015436990232197286989970769529853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ad95dcf850bab7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P04AtanH1 = N3.frac (2448475571144895334692578305477377116486076386707946030718995549101080445621780846581061089422058587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_177c391b6c9bce13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15319502563034423566201 : Int) * (2448475571144895334692578305477377116486076386707946030718995549101080445621780846581061089422058587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-37509427787681398185104533757755881695807973652063359289057912903880784755684759196583363100240595693207203895599295017987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH1) = N3.frac (-37509427787681398185104533757755881695807973652063359289057912903880784755684759196583363100240595693207203895599295017987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-37509427787681398185104533757755881695807973652063359289057912903880784755684759196583363100240595693207203895599295017987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8909986399783456864972655397232680262856622598501196112669176757509463225532669980195137786015436990232197286989970769529853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH1)) = N3.frac (8909986399783456864972655397232680262856622598501196112669176757509463225532669980195137786015436990232197286989970769529853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8909986399783456864972655397232680262856622598501196112669176757509463225532669980195137786015436990232197286989970769529853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8909986399783456864972655397232680262856622598501196112669176757509463225532669980195137786015436990232197286989970769529853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P04AtanDown ^ 2)) * q11EdgeS005G016082P04AtanH1)) = q11EdgeS005G016082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P04AtanDown ^ 2) 0 5 q11EdgeS005G016082P04AtanH1 q11EdgeS005G016082P04AtanH0 q11EdgeS005G016082P04AtanH1_exact hBridge33
theorem q11EdgeS005G016082P04AtanP0_exact : (q11EdgeS005G016082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G016082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3778c6c020b58152 : q11EdgeS005G016082P04AtanP1 = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanP1_exact : (q11EdgeS005G016082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G016082P04AtanP1 = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3778c6c020b58152
  have hBridge2 : q11EdgeS005G016082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge10 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15319502563034423566201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P04AtanP0 * (q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15319502563034423566201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15319502563034423566201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P04AtanP0 * (q11EdgeS005G016082P04AtanDown ^ 2)) = q11EdgeS005G016082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04AtanDown ^ 2) 0 q11EdgeS005G016082P04AtanP0 q11EdgeS005G016082P04AtanP1 q11EdgeS005G016082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_096a62780f31787e : q11EdgeS005G016082P04AtanP2 = N3.frac (234687158778818272790288824328235994629572401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanP2_exact : (q11EdgeS005G016082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G016082P04AtanP2 = N3.frac (234687158778818272790288824328235994629572401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_096a62780f31787e
  have hBridge2 : q11EdgeS005G016082P04AtanP1 = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3778c6c020b58152
  have hBridge3 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge10 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15319502563034423566201 : Int) * (15319502563034423566201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (234687158778818272790288824328235994629572401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P04AtanP1 * (q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (234687158778818272790288824328235994629572401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234687158778818272790288824328235994629572401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (234687158778818272790288824328235994629572401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P04AtanP1 * (q11EdgeS005G016082P04AtanDown ^ 2)) = q11EdgeS005G016082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04AtanDown ^ 2) 1 q11EdgeS005G016082P04AtanP1 q11EdgeS005G016082P04AtanP2 q11EdgeS005G016082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_de48956e207c23b6 : q11EdgeS005G016082P04AtanP3 = N3.frac (3595290530423373249068810054936613057330762123828245929018146018601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanP3_exact : (q11EdgeS005G016082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G016082P04AtanP3 = N3.frac (3595290530423373249068810054936613057330762123828245929018146018601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de48956e207c23b6
  have hBridge2 : q11EdgeS005G016082P04AtanP2 = N3.frac (234687158778818272790288824328235994629572401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_096a62780f31787e
  have hBridge3 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge10 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234687158778818272790288824328235994629572401 : Int) * (15319502563034423566201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3595290530423373249068810054936613057330762123828245929018146018601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P04AtanP2 * (q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (3595290530423373249068810054936613057330762123828245929018146018601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3595290530423373249068810054936613057330762123828245929018146018601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3595290530423373249068810054936613057330762123828245929018146018601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P04AtanP2 * (q11EdgeS005G016082P04AtanDown ^ 2)) = q11EdgeS005G016082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04AtanDown ^ 2) 2 q11EdgeS005G016082P04AtanP2 q11EdgeS005G016082P04AtanP3 q11EdgeS005G016082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4ad15f09687107c1 : q11EdgeS005G016082P04AtanP4 = N3.frac (55078062495674258685801130393558667178848281241167883379711188988757530070764596100904801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanP4_exact : (q11EdgeS005G016082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G016082P04AtanP4 = N3.frac (55078062495674258685801130393558667178848281241167883379711188988757530070764596100904801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ad15f09687107c1
  have hBridge2 : q11EdgeS005G016082P04AtanP3 = N3.frac (3595290530423373249068810054936613057330762123828245929018146018601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de48956e207c23b6
  have hBridge3 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge10 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3595290530423373249068810054936613057330762123828245929018146018601 : Int) * (15319502563034423566201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (55078062495674258685801130393558667178848281241167883379711188988757530070764596100904801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P04AtanP3 * (q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (55078062495674258685801130393558667178848281241167883379711188988757530070764596100904801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55078062495674258685801130393558667178848281241167883379711188988757530070764596100904801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (55078062495674258685801130393558667178848281241167883379711188988757530070764596100904801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P04AtanP3 * (q11EdgeS005G016082P04AtanDown ^ 2)) = q11EdgeS005G016082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04AtanDown ^ 2) 3 q11EdgeS005G016082P04AtanP3 q11EdgeS005G016082P04AtanP4 q11EdgeS005G016082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_878b9ff004657fec : q11EdgeS005G016082P04AtanP5 = N3.frac (843768519569451965680798086892421475008053523825824620265011070993124895839042718418599118827071485893222231001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanP5_exact : (q11EdgeS005G016082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G016082P04AtanP5 = N3.frac (843768519569451965680798086892421475008053523825824620265011070993124895839042718418599118827071485893222231001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_878b9ff004657fec
  have hBridge2 : q11EdgeS005G016082P04AtanP4 = N3.frac (55078062495674258685801130393558667178848281241167883379711188988757530070764596100904801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ad15f09687107c1
  have hBridge3 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge10 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55078062495674258685801130393558667178848281241167883379711188988757530070764596100904801 : Int) * (15319502563034423566201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (843768519569451965680798086892421475008053523825824620265011070993124895839042718418599118827071485893222231001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P04AtanP4 * (q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (843768519569451965680798086892421475008053523825824620265011070993124895839042718418599118827071485893222231001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (843768519569451965680798086892421475008053523825824620265011070993124895839042718418599118827071485893222231001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (843768519569451965680798086892421475008053523825824620265011070993124895839042718418599118827071485893222231001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P04AtanP4 * (q11EdgeS005G016082P04AtanDown ^ 2)) = q11EdgeS005G016082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04AtanDown ^ 2) 4 q11EdgeS005G016082P04AtanP4 q11EdgeS005G016082P04AtanP5 q11EdgeS005G016082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ae15c83ccd9c5c9 : q11EdgeS005G016082P04AtanP6 = N3.frac (12926113998151980566244093125791850024640771824901035633223908445911660091951652705947993024198812830722060272914002328649067837997201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanP6_exact : (q11EdgeS005G016082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G016082P04AtanP6 = N3.frac (12926113998151980566244093125791850024640771824901035633223908445911660091951652705947993024198812830722060272914002328649067837997201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ae15c83ccd9c5c9
  have hBridge2 : q11EdgeS005G016082P04AtanP5 = N3.frac (843768519569451965680798086892421475008053523825824620265011070993124895839042718418599118827071485893222231001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_878b9ff004657fec
  have hBridge3 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123771978101 : Int) * (-123771978101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15319502563034423566201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P04AtanDown ^ 2) = (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanDown) := pow_two q11EdgeS005G016082P04AtanDown
  have hBridge10 : (q11EdgeS005G016082P04AtanDown ^ 2) = N3.frac (15319502563034423566201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (843768519569451965680798086892421475008053523825824620265011070993124895839042718418599118827071485893222231001 : Int) * (15319502563034423566201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12926113998151980566244093125791850024640771824901035633223908445911660091951652705947993024198812830722060272914002328649067837997201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P04AtanP5 * (q11EdgeS005G016082P04AtanDown ^ 2)) = N3.frac (12926113998151980566244093125791850024640771824901035633223908445911660091951652705947993024198812830722060272914002328649067837997201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12926113998151980566244093125791850024640771824901035633223908445911660091951652705947993024198812830722060272914002328649067837997201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12926113998151980566244093125791850024640771824901035633223908445911660091951652705947993024198812830722060272914002328649067837997201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P04AtanP5 * (q11EdgeS005G016082P04AtanDown ^ 2)) = q11EdgeS005G016082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P04AtanDown ^ 2) 5 q11EdgeS005G016082P04AtanP5 q11EdgeS005G016082P04AtanP6 q11EdgeS005G016082P04AtanP5_exact hBridge19
def q11EdgeS005G016082P04AtanSeries : QI := ⟨((-17331748499231417076646754058327624733045334518148588582036934811051639270287436915511696305152488816422154051864760994063236881549385568610867824011517892514029 : Rat) / (45045 * 2 ^ 520)), ((-17331748499079710670655707833567754141413191575354371569230116701254197405910226787470900505251025155981359324986319092308544292341892853620938818063247975100179 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G016082P04AtanShifted : QI := ⟨((1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G016082P04AtanPositive : QI := ⟨((1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G016082P04AtanValue : QI := ⟨((-146103783797 : Rat) / 1099511627776), ((-146103783795 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_95e1857302b660ca : q11EdgeS005G016082P04AtanSeries.lo = N3.frac (-17331748499231417076646754058327624733045334518148588582036934811051639270287436915511696305152488816422154051864760994063236881549385568610867824011517892514029) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_525cfce59472874d : q11EdgeS005G016082P04AtanSeries.hi = N3.frac (-17331748499079710670655707833567754141413191575354371569230116701254197405910226787470900505251025155981359324986319092308544292341892853620938818063247975100179) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanSeries_exact : atser q11EdgeS005G016082P04AtanRatio = q11EdgeS005G016082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082P04AtanRatio q11EdgeS005G016082P04AtanDown q11EdgeS005G016082P04AtanUp q11EdgeS005G016082P04AtanH0 q11EdgeS005G016082P04AtanP6 q11EdgeS005G016082P04AtanSeries
    q11EdgeS005G016082P04AtanDown_exact q11EdgeS005G016082P04AtanUp_exact q11EdgeS005G016082P04AtanH0_exact q11EdgeS005G016082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P04AtanDown = N3.frac (-123771978101) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P04AtanUp = N3.frac (-30942994525) (274877906944) := by simp only [q11EdgeS005G016082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P04AtanH0 = N3.frac (8909986399783456864972655397232680262856622598501196112669176757509463225532669980195137786015436990232197286989970769529853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ad95dcf850bab7d
  have hBridge7 : q11EdgeS005G016082P04AtanP6 = N3.frac (12926113998151980566244093125791850024640771824901035633223908445911660091951652705947993024198812830722060272914002328649067837997201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ae15c83ccd9c5c9
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-123771978101 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-123771978101 : Int) * (8909986399783456864972655397232680262856622598501196112669176757509463225532669980195137786015436990232197286989970769529853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1102806641554205854233473617790102757495824815964511760679595674288159469650894452848772697757380291202964873510434274292879083581749153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanH0) = N3.frac (-1102806641554205854233473617790102757495824815964511760679595674288159469650894452848772697757380291202964873510434274292879083581749153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G016082P04AtanDown) = N3.frac (123771978101) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-123771978101) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (123771978101 : Int) * (12926113998151980566244093125791850024640771824901035633223908445911660091951652705947993024198812830722060272914002328649067837997201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1599890698710296493114941474186113499534113920703388788887610264197006935881595605071352385036036224754328664116713979677815429358652977871295301 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G016082P04AtanDown) * q11EdgeS005G016082P04AtanP6) = N3.frac (1599890698710296493114941474186113499534113920703388788887610264197006935881595605071352385036036224754328664116713979677815429358652977871295301) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1599890698710296493114941474186113499534113920703388788887610264197006935881595605071352385036036224754328664116713979677815429358652977871295301 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1599890698710296493114941474186113499534113920703388788887610264197006935881595605071352385036036224754328664116713979677815429358652977871295301 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G016082P04AtanDown) * q11EdgeS005G016082P04AtanP6) / (13 : Rat)) = N3.frac (1599890698710296493114941474186113499534113920703388788887610264197006935881595605071352385036036224754328664116713979677815429358652977871295301) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1102806641554205854233473617790102757495824815964511760679595674288159469650894452848772697757380291202964873510434274292879083581749153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1599890698710296493114941474186113499534113920703388788887610264197006935881595605071352385036036224754328664116713979677815429358652977871295301 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17331748499231417076646754058327624733045334518148588582036934811051639270287436915511696305152488816422154051864760994063236881549385568610867824011517892514029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanH0) - (((-q11EdgeS005G016082P04AtanDown) * q11EdgeS005G016082P04AtanP6) / (13 : Rat))) = N3.frac (-17331748499231417076646754058327624733045334518148588582036934811051639270287436915511696305152488816422154051864760994063236881549385568610867824011517892514029) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1102806641554205854233473617790102757495824815964511760679595674288159469650894452848772697757380291202964873510434274292879083581749153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1599890698710296493114941474186113499534113920703388788887610264197006935881595605071352385036036224754328664116713979677815429358652977871295301 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17331748499220329834104691703630338188629224751596817172566460326744648131156551657446036847609344344393854320827213496420908053670218307685412358874869816078099 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanH0) + (((-q11EdgeS005G016082P04AtanDown) * q11EdgeS005G016082P04AtanP6) / (13 : Rat))) = N3.frac (-17331748499220329834104691703630338188629224751596817172566460326744648131156551657446036847609344344393854320827213496420908053670218307685412358874869816078099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-30942994525 : Int) * 1099511627776 - (-123771978101 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G016082P04AtanUp - q11EdgeS005G016082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17331748499220329834104691703630338188629224751596817172566460326744648131156551657446036847609344344393854320827213496420908053670218307685412358874869816078099 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17331748499079710670655707833567754141413191575354371569230116701254197405910226787470900505251025155981359324986319092308544292341892853620938818063247975100179 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanH0) + (((-q11EdgeS005G016082P04AtanDown) * q11EdgeS005G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P04AtanUp - q11EdgeS005G016082P04AtanDown)) = N3.frac (-17331748499079710670655707833567754141413191575354371569230116701254197405910226787470900505251025155981359324986319092308544292341892853620938818063247975100179) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G016082P04AtanSeries.lo = N3.frac (-17331748499231417076646754058327624733045334518148588582036934811051639270287436915511696305152488816422154051864760994063236881549385568610867824011517892514029) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95e1857302b660ca
  have hBridge53 : q11EdgeS005G016082P04AtanSeries.hi = N3.frac (-17331748499079710670655707833567754141413191575354371569230116701254197405910226787470900505251025155981359324986319092308544292341892853620938818063247975100179) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_525cfce59472874d
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17331748499231417076646754058327624733045334518148588582036934811051639270287436915511696305152488816422154051864760994063236881549385568610867824011517892514029 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17331748499231417076646754058327624733045334518148588582036934811051639270287436915511696305152488816422154051864760994063236881549385568610867824011517892514029 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanH0) - (((-q11EdgeS005G016082P04AtanDown) * q11EdgeS005G016082P04AtanP6) / (13 : Rat))) = q11EdgeS005G016082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17331748499079710670655707833567754141413191575354371569230116701254197405910226787470900505251025155981359324986319092308544292341892853620938818063247975100179 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17331748499079710670655707833567754141413191575354371569230116701254197405910226787470900505251025155981359324986319092308544292341892853620938818063247975100179 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G016082P04AtanDown * q11EdgeS005G016082P04AtanH0) + (((-q11EdgeS005G016082P04AtanDown) * q11EdgeS005G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P04AtanUp - q11EdgeS005G016082P04AtanDown)) = q11EdgeS005G016082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c8d7689f583bf221 : q11EdgeS005G016082P04AtanShifted.lo = N3.frac (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1901274b92c5ecfe : q11EdgeS005G016082P04AtanShifted.hi = N3.frac (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanShifted_exact : atanS q11EdgeS005G016082P04AtanReduced = q11EdgeS005G016082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082P04AtanReduced q11EdgeS005G016082P04AtanRatio q11EdgeS005G016082P04AtanIndex q11EdgeS005G016082P04AtanSeries q11EdgeS005G016082P04AtanShifted
    q11EdgeS005G016082P04AtanIndex_exact q11EdgeS005G016082P04AtanRatio_exact q11EdgeS005G016082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P04AtanSeries.lo = N3.frac (-17331748499231417076646754058327624733045334518148588582036934811051639270287436915511696305152488816422154051864760994063236881549385568610867824011517892514029) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95e1857302b660ca
  have hBridge9 : q11EdgeS005G016082P04AtanSeries.hi = N3.frac (-17331748499079710670655707833567754141413191575354371569230116701254197405910226787470900505251025155981359324986319092308544292341892853620938818063247975100179) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_525cfce59472874d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17331748499231417076646754058327624733045334518148588582036934811051639270287436915511696305152488816422154051864760994063236881549385568610867824011517892514029 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G016082P04AtanSeries.lo) = N3.frac (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17331748499079710670655707833567754141413191575354371569230116701254197405910226787470900505251025155981359324986319092308544292341892853620938818063247975100179 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G016082P04AtanSeries.hi) = N3.frac (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082P04AtanShifted.lo = N3.frac (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8d7689f583bf221
  have hBridge21 : q11EdgeS005G016082P04AtanShifted.hi = N3.frac (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1901274b92c5ecfe
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G016082P04AtanSeries.lo) = q11EdgeS005G016082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G016082P04AtanSeries.hi) = q11EdgeS005G016082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c80502d180e70a3a : q11EdgeS005G016082P04AtanPositive.lo = N3.frac (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9d4617ef199f328 : q11EdgeS005G016082P04AtanPositive.hi = N3.frac (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P04AtanPositive_exact : atanP q11EdgeS005G016082P04AtanMagnitude = q11EdgeS005G016082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082P04AtanMagnitude q11EdgeS005G016082P04AtanReduced q11EdgeS005G016082P04AtanShifted q11EdgeS005G016082P04AtanPositive
    q11EdgeS005G016082P04AtanReduced_exact q11EdgeS005G016082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P04AtanMagnitude = N3.frac (23525502880578304021) (175999139655000000000) := by simp only [q11EdgeS005G016082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (23525502880578304021 : Int) * 1 ≤ (1 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P04AtanShifted.lo = N3.frac (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8d7689f583bf221
  have hBridge10 : q11EdgeS005G016082P04AtanShifted.hi = N3.frac (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1901274b92c5ecfe
  have hBridge11 : q11EdgeS005G016082P04AtanPositive.lo = N3.frac (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80502d180e70a3a
  have hBridge12 : q11EdgeS005G016082P04AtanPositive.hi = N3.frac (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d4617ef199f328
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G016082P04AtanShifted.lo = q11EdgeS005G016082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G016082P04AtanShifted.hi = q11EdgeS005G016082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G016082P04AtanValue_exact : atanI q11EdgeS005G016082P04AtanArgument = q11EdgeS005G016082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082P04AtanArgument q11EdgeS005G016082P04AtanMagnitude q11EdgeS005G016082P04AtanPositive q11EdgeS005G016082P04AtanValue
    q11EdgeS005G016082P04AtanMagnitude_exact q11EdgeS005G016082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P04AtanArgument = N3.frac (-23525502880578304021) (175999139655000000000) := by simp only [q11EdgeS005G016082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-23525502880578304021 : Int) * 1 < (0 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P04AtanPositive.lo = N3.frac (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80502d180e70a3a
  have hBridge10 : q11EdgeS005G016082P04AtanPositive.hi = N3.frac (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d4617ef199f328
  have hBridge11 : (-q11EdgeS005G016082P04AtanPositive.hi) = N3.frac (-1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-146103783797 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5318285364142345359375555942596444002779879227614347916377224668111574343445217690061349020575537461396791327111273282318028127472579948518203162068449880072393453416210235392 rfl
  have hInt14 : (-1959323106214010722100553735535463340823769769514631161039836919259962495224740803486476313278677631241248087214999670511214394558646235844562018869561886651996435051776285533 : Int) * 1099511627776 < ((-146103783797 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9426702629125825694098857046763476378379984868786637427850261299477460342459638842410341110306497814489377741541321057542991004638360804490515190457894311927606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G016082P04AtanPositive.hi)) = N3.frac (-146103783797) 1099511627776 := root129_rdn_cert (-146103783797 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G016082P04AtanPositive.lo) = N3.frac (-1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-146103783795 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6480867040145474423313474472555228592553313426551254273071552296726053942518946636752922189693569371527494001542442571658508902021605544745951018475245618683924862352937189375 rfl
  have hInt19 : (-1959323106199542871768267755753315560763621276292505309382091574822134711969794692326216246998540466428334628782607824599840788682284201023985239895246514792027544184125940899 : Int) * 1099511627776 ≤ (-146103783795 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8264120953122696630160938516804691788606550669849731071155933670862980743385909895718767941188465904358675067110151768202510230089335208262767334051098573316075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G016082P04AtanPositive.lo)) = N3.frac (-146103783795) 1099511627776 := root129_rup_cert (-146103783795 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G016082P04AtanValue.lo = N3.frac (-146103783797) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G016082P04AtanValue.hi = N3.frac (-146103783795) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-146103783797 : Int) * 1099511627776 = (-146103783797 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G016082P04AtanPositive.hi)) = q11EdgeS005G016082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-146103783795 : Int) * 1099511627776 = (-146103783795 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G016082P04AtanPositive.lo)) = q11EdgeS005G016082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G016082P04 : EV := ⟨⟨((-7487790683 : Rat) / 1099511627776), ((-935973835 : Rat) / 137438953472)⟩, ⟨((7499236775 : Rat) / 137438953472), ((119987788401 : Rat) / 2199023255552)⟩, ⟨((-146103783797 : Rat) / 1099511627776), ((-146103783795 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G016082P04AtU_exact : edge q11EdgeS005G016082P04U q11EdgeS005G016082Y = q11EdgeS005G016082P04 := by
  refine q11Edge082_exact q11EdgeS005G016082P04U q11EdgeS005G016082Y q11EdgeS005G016082P04LogArgument q11EdgeS005G016082P04AtanArgument q11EdgeS005G016082P04LogValue q11EdgeS005G016082P04AtanValue q11EdgeS005G016082P04
    q11EdgeS005G016082P04LogArgument_exact q11EdgeS005G016082P04AtanArgument_exact q11EdgeS005G016082P04LogValue_exact q11EdgeS005G016082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P04U = N3.frac (-23525502880578304021) (168135417552297605000) := by simp only [q11EdgeS005G016082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-23525502880578304021 : Int) * 1 < (0 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G016082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082P04LogValue.lo = N3.frac (7499236775) (68719476736) := by simp only [q11EdgeS005G016082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082P04LogValue.hi = N3.frac (119987788401) (1099511627776) := by simp only [q11EdgeS005G016082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (7499236775 : Int) * (137438953472 : Int) = (7499236775 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.lo) = N3.frac (7499236775) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (119987788401 : Int) * (2199023255552 : Int) = (119987788401 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.hi) = N3.frac (119987788401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082P04AtanValue.lo = N3.frac (-146103783797) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082P04AtanValue.hi = N3.frac (-146103783795) (1099511627776) := by simp only [q11EdgeS005G016082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((119987788401 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2079035467151 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2079035467151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-23525502880578304021 : Int) * (-2079035467151 : Int) * (369733693279448362564672552960000 : Int) = (48910354871285310465335036714171 : Int) * 168135417552297605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.hi) - (1 : Rat))) = N3.frac (48910354871285310465335036714171) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (-146103783797 : Int) * (577708895749138066507300864 : Int) = (-80356688276912903656359375 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082P04AtanValue.lo) = N3.frac (-80356688276912903656359375) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((48910354871285310465335036714171 : Int) * 577708895749138066507300864 + (-80356688276912903656359375 : Int) * 369733693279448362564672552960000) * (369733693279448362564672552960000 : Int) = (-2517925625938947874734963285829 : Int) * 369733693279448362564672552960000 * 577708895749138066507300864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P04AtanValue.lo)) = N3.frac (-2517925625938947874734963285829) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((7499236775 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-129939716697 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.lo) - (1 : Rat)) = N3.frac (-129939716697) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (23108355829965522660292034560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-23525502880578304021 : Int) * (-129939716697 : Int) * (23108355829965522660292034560000 : Int) = (3056897179456802248013475938637 : Int) * 168135417552297605000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.lo) - (1 : Rat))) = N3.frac (3056897179456802248013475938637) (23108355829965522660292034560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (-146103783795 : Int) * (577708895749138066507300864 : Int) = (-80356688275812909033515625 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082P04AtanValue.hi) = N3.frac (-80356688275812909033515625) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23108355829965522660292034560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (23108355829965522660292034560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3056897179456802248013475938637 : Int) * 577708895749138066507300864 + (-80356688275812909033515625 : Int) * 23108355829965522660292034560000) * (23108355829965522660292034560000 : Int) = (-157370351575714113327149061363 : Int) * 23108355829965522660292034560000 * 577708895749138066507300864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P04AtanValue.hi)) = N3.frac (-157370351575714113327149061363) (23108355829965522660292034560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (369733693279448362564672552960000 : Nat) := by decide +kernel
  have hInt79 : (-7487790683 : Int) * 369733693279448362564672552960000 ≤ (-2517925625938947874734963285829 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2517925625938947874734963285829 : Int) * 1099511627776 < ((-7487790683 : Int)+1) * 369733693279448362564672552960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P04AtanValue.lo))) = N3.frac (-7487790683) 1099511627776 := root129_rdn_cert (-7487790683 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23108355829965522660292034560000 : Nat) := by decide +kernel
  have hInt83 : ((-7487790680 : Int)-1) * 23108355829965522660292034560000 < (-157370351575714113327149061363 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-157370351575714113327149061363 : Int) * 1099511627776 ≤ (-7487790680 : Int) * 23108355829965522660292034560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P04AtanValue.hi))) = N3.frac (-7487790680) 1099511627776 := root129_rup_cert (-7487790680 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082P04.g.lo = N3.frac (-7487790683) (1099511627776) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-7487790683 : Int) * 1099511627776 = (-7487790683 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P04AtanValue.lo))) = q11EdgeS005G016082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082P04.g.hi = N3.frac (-935973835) (137438953472) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-7487790680 : Int) * 137438953472 = (-935973835 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P04AtanValue.hi))) = q11EdgeS005G016082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082P04.l.lo = N3.frac (7499236775) (137438953472) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7499236775 : Int) * 137438953472 = (7499236775 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.lo) = q11EdgeS005G016082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082P04.l.hi = N3.frac (119987788401) (2199023255552) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (119987788401 : Int) * 2199023255552 = (119987788401 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P04LogValue.hi) = q11EdgeS005G016082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082P04.a.lo = N3.frac (-146103783797) (1099511627776) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-146103783797 : Int) * 1099511627776 = (-146103783797 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082P04AtanValue.lo = q11EdgeS005G016082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082P04.a.hi = N3.frac (-146103783795) (1099511627776) := by simp only [q11EdgeS005G016082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-146103783795 : Int) * 1099511627776 = (-146103783795 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082P04AtanValue.hi = q11EdgeS005G016082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082P04_exact : edge (q11EdgeS005G016082X - pinnedEdge 4) q11EdgeS005G016082Y = q11EdgeS005G016082P04 := by
  rw [q11EdgeS005G016082P04U_exact]
  exact q11EdgeS005G016082P04AtU_exact

end Li2Lean.P0.Q11Data
end
