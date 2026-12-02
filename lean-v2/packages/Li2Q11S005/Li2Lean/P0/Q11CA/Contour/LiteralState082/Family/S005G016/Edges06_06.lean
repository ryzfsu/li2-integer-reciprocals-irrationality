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

def q11EdgeS005G016082P06U : Rat := ((-65559357268652705271 : Rat) / 168135417552297605000)
def q11EdgeS005G016082P06LogArgument : Rat := ((35273726484779039818953817543426791183441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082P06AtanArgument : Rat := ((-21853119089550901757 : Rat) / 58666379885000000000)
theorem q11EdgeS005G016082P06U_exact : q11EdgeS005G016082X - pinnedEdge 6 = q11EdgeS005G016082P06U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 32 - (32 : Int) * 168135417552297605000) * (168135417552297605000 : Int) = (-65559357268652705271 : Int) * 168135417552297605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X - pinnedEdge 6) = N3.frac (-65559357268652705271) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082P06U = N3.frac (-65559357268652705271) (168135417552297605000) := by simp only [q11EdgeS005G016082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-65559357268652705271 : Int) * 168135417552297605000 = (-65559357268652705271 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X - pinnedEdge 6) = q11EdgeS005G016082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082P06LogArgument_exact : q11EdgeS005G016082P06U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082P06LogArgument := by
  have hBridge1 : q11EdgeS005G016082P06U = N3.frac (-65559357268652705271) (168135417552297605000) := by simp only [q11EdgeS005G016082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65559357268652705271 : Int) * (-65559357268652705271 : Int) * (28269518635485465554585214488736025000000 : Int) = (4298029325478846299928817543426791183441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P06U * q11EdgeS005G016082P06U) = N3.frac (4298029325478846299928817543426791183441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06U ^ 2) = (q11EdgeS005G016082P06U * q11EdgeS005G016082P06U) := pow_two q11EdgeS005G016082P06U
  have hBridge8 : (q11EdgeS005G016082P06U ^ 2) = N3.frac (4298029325478846299928817543426791183441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4298029325478846299928817543426791183441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (35273726484779039818953817543426791183441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082P06U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (35273726484779039818953817543426791183441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082P06LogArgument = N3.frac (35273726484779039818953817543426791183441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35273726484779039818953817543426791183441 : Int) * 28269518635485465554585214488736025000000 = (35273726484779039818953817543426791183441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082P06U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082P06AtanArgument_exact : q11EdgeS005G016082P06U / q11EdgeS005G016082Y = q11EdgeS005G016082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G016082P06U = N3.frac (-65559357268652705271) (168135417552297605000) := by simp only [q11EdgeS005G016082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65559357268652705271 : Int) * 33627083510459521 * (58666379885000000000 : Int) = (-21853119089550901757 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P06U / q11EdgeS005G016082Y) = N3.frac (-21853119089550901757) (58666379885000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082P06AtanArgument = N3.frac (-21853119089550901757) (58666379885000000000) := by simp only [q11EdgeS005G016082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-21853119089550901757 : Int) * 58666379885000000000 = (-21853119089550901757 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P06U / q11EdgeS005G016082Y) = q11EdgeS005G016082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082P06LogK : Int := 0
def q11EdgeS005G016082P06LogDown : Rat := ((1371932537129 : Rat) / 1099511627776)
def q11EdgeS005G016082P06LogUp : Rat := ((685966268565 : Rat) / 549755813888)
def q11EdgeS005G016082P06LogY : Rat := ((272420909353 : Rat) / 2471444164905)
theorem q11EdgeS005G016082P06LogK_exact : logRed q11EdgeS005G016082P06LogArgument = q11EdgeS005G016082P06LogK := by
  have hBridge1 : q11EdgeS005G016082P06LogArgument = N3.frac (35273726484779039818953817543426791183441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1405010529771005011334125409059574973839 : Int) * 35273726484779039818953817543426791183441 + (1753123488744747351288404272066011114457 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082P06LogArgument.num = (35273726484779039818953817543426791183441 : Int) ∧ q11EdgeS005G016082P06LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (-1405010529771005011334125409059574973839) (1753123488744747351288404272066011114457) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35273726484779039818953817543426791183441 := by decide +kernel
  have hInt6 : (35273726484779039818953817543426791183441 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 35273726484779039818953817543426791183441 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (35273726484779039818953817543426791183441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (35273726484779039818953817543426791183441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P06LogArgument / pow2z (0 : Int)) = N3.frac (35273726484779039818953817543426791183441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (35273726484779039818953817543426791183441 : Int) * 3 ≤ (4 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G016082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 28269518635485465554585214488736025000000 ≤ (35273726484779039818953817543426791183441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G016082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35273726484779039818953817543426791183441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G016082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G016082P06LogDown_exact : rdn (q11EdgeS005G016082P06LogArgument / pow2z q11EdgeS005G016082P06LogK) = q11EdgeS005G016082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P06LogArgument = N3.frac (35273726484779039818953817543426791183441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (35273726484779039818953817543426791183441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (35273726484779039818953817543426791183441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P06LogArgument / pow2z q11EdgeS005G016082P06LogK) = N3.frac (35273726484779039818953817543426791183441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28269518635485465554585214488736025000000 : Nat) := by decide +kernel
  have hInt17 : (1371932537129 : Int) * 28269518635485465554585214488736025000000 ≤ (35273726484779039818953817543426791183441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (35273726484779039818953817543426791183441 : Int) * 1099511627776 < ((1371932537129 : Int)+1) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082P06LogArgument / pow2z q11EdgeS005G016082P06LogK)) = N3.frac (1371932537129) 1099511627776 := root129_rdn_cert (1371932537129 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P06LogDown = N3.frac (1371932537129) (1099511627776) := by simp only [q11EdgeS005G016082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1371932537129 : Int) * 1099511627776 = (1371932537129 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082P06LogArgument / pow2z q11EdgeS005G016082P06LogK)) = q11EdgeS005G016082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P06LogUp_exact : rup (q11EdgeS005G016082P06LogArgument / pow2z q11EdgeS005G016082P06LogK) = q11EdgeS005G016082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P06LogArgument = N3.frac (35273726484779039818953817543426791183441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (35273726484779039818953817543426791183441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (35273726484779039818953817543426791183441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P06LogArgument / pow2z q11EdgeS005G016082P06LogK) = N3.frac (35273726484779039818953817543426791183441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28269518635485465554585214488736025000000 : Nat) := by decide +kernel
  have hInt17 : ((1371932537130 : Int)-1) * 28269518635485465554585214488736025000000 < (35273726484779039818953817543426791183441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (35273726484779039818953817543426791183441 : Int) * 1099511627776 ≤ (1371932537130 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082P06LogArgument / pow2z q11EdgeS005G016082P06LogK)) = N3.frac (1371932537130) 1099511627776 := root129_rup_cert (1371932537130 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P06LogUp = N3.frac (685966268565) (549755813888) := by simp only [q11EdgeS005G016082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1371932537130 : Int) * 549755813888 = (685966268565 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082P06LogArgument / pow2z q11EdgeS005G016082P06LogK)) = q11EdgeS005G016082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P06LogY_exact : logCoordinate q11EdgeS005G016082P06LogDown = q11EdgeS005G016082P06LogY := by
  have hBridge1 : q11EdgeS005G016082P06LogDown = N3.frac (1371932537129) (1099511627776) := by simp only [q11EdgeS005G016082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1371932537129 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (272420909353 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082P06LogDown - (1 : Rat)) = N3.frac (272420909353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1371932537129 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2471444164905 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P06LogDown + (1 : Rat)) = N3.frac (2471444164905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (272420909353 : Int) * 1099511627776 * (2471444164905 : Int) = (272420909353 : Int) * 1099511627776 * (2471444164905 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082P06LogDown - (1 : Rat)) / (q11EdgeS005G016082P06LogDown + (1 : Rat))) = N3.frac (272420909353) (2471444164905) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082P06LogDown = ((q11EdgeS005G016082P06LogDown - (1 : Rat)) / (q11EdgeS005G016082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082P06LogDown = N3.frac (272420909353) (2471444164905) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (272420909353 : Int) * 2471444164905 = (272420909353 : Int) * 2471444164905 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082P06LogDown = q11EdgeS005G016082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082P06LogH0 : Rat := ((219101695513064683056074448837745308003078468140837103942701972229907404283122147575350318566913661257034822423826288700861556 : Rat) / 218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375)
def q11EdgeS005G016082P06LogH1 : Rat := ((11996007359991342355566371093752568018995316745151233135144189785002393235006605963972701273885218309 : Rat) / 35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375)
def q11EdgeS005G016082P06LogH2 : Rat := ((1180029236200658260545149839626546708181159383351616831477491915056726070176 : Rat) / 5848901265668402096347484213700166837246077221642434655043307669155098109375)
def q11EdgeS005G016082P06LogH3 : Rat := ((138101978033733561780794768088044287026667948656989 : Rat) / 957574745215369341481641275193325269953895741399375)
def q11EdgeS005G016082P06LogH4 : Rat := ((2513196934420264450228028 : Rat) / 22396132954224233723416425)
def q11EdgeS005G016082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P06LogP1 : Rat := ((74213151852715442878609 : Rat) / 6108036260242972833659025)
def q11EdgeS005G016082P06LogP2 : Rat := ((5507591907914201571887795297580288332309774881 : Rat) / 37308106956442961356427582150389296231969963950625)
def q11EdgeS005G016082P06LogP3 : Rat := ((408735754604823409250647817546400743085704536404352150934771400420529 : Rat) / 227879270090976705052499384949357149503093917726328622923765233863185640625)
def q11EdgeS005G016082P06LogP4 : Rat := ((30333568624121995007227564700093821156848490177641781357726993223575929036077937460898564161 : Rat) / 1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625)
def q11EdgeS005G016082P06LogP5 : Rat := ((2251149734536730261299490580231380402809495228491090085467943579486418200423445358286877560641358721295100720932049 : Rat) / 8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625)
def q11EdgeS005G016082P06LogP6 : Rat := ((167064917092374420799639577764141691419064015284138440559154071024849511472901083514698350236674876349893437549989181618856964318044639841 : Rat) / 51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625)
theorem q11EdgeS005G016082P06LogH6_exact : hsum (q11EdgeS005G016082P06LogY ^ 2) 6 0 = q11EdgeS005G016082P06LogH6 := by
  have hBridge1 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge8 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082P06LogH5_exact : hsum (q11EdgeS005G016082P06LogY ^ 2) 5 1 = q11EdgeS005G016082P06LogH5 := by
  have hBridge1 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge8 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74213151852715442878609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6108036260242972833659025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH6)) = q11EdgeS005G016082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 5 0 q11EdgeS005G016082P06LogH6 q11EdgeS005G016082P06LogH5 q11EdgeS005G016082P06LogH6_exact hBridge32
theorem q11EdgeS005G016082P06LogH4_exact : hsum (q11EdgeS005G016082P06LogY ^ 2) 4 2 = q11EdgeS005G016082P06LogH4 := by
  have hBridge1 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge8 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P06LogH4 = N3.frac (2513196934420264450228028) (22396132954224233723416425) := by simp only [q11EdgeS005G016082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67188398862672701170249275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74213151852715442878609 : Int) * (1 : Int) * (67188398862672701170249275 : Int) = (74213151852715442878609 : Int) * 6108036260242972833659025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH5) = N3.frac (74213151852715442878609) (67188398862672701170249275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67188398862672701170249275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22396132954224233723416425 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67188398862672701170249275 + (74213151852715442878609 : Int) * 9) * (22396132954224233723416425 : Int) = (2513196934420264450228028 : Int) * 9 * 67188398862672701170249275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH5)) = N3.frac (2513196934420264450228028) (22396132954224233723416425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22396132954224233723416425 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22396132954224233723416425 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2513196934420264450228028 : Int) * 22396132954224233723416425 = (2513196934420264450228028 : Int) * 22396132954224233723416425 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH5)) = q11EdgeS005G016082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 4 1 q11EdgeS005G016082P06LogH5 q11EdgeS005G016082P06LogH4 q11EdgeS005G016082P06LogH5_exact hBridge32
theorem q11EdgeS005G016082P06LogH3_exact : hsum (q11EdgeS005G016082P06LogY ^ 2) 3 3 = q11EdgeS005G016082P06LogH3 := by
  have hBridge1 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge8 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P06LogH3 = N3.frac (138101978033733561780794768088044287026667948656989) (957574745215369341481641275193325269953895741399375) := by simp only [q11EdgeS005G016082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P06LogH4 = N3.frac (2513196934420264450228028) (22396132954224233723416425) := by simp only [q11EdgeS005G016082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22396132954224233723416425 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (136796392173624191640234467884760752850556534485625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74213151852715442878609 : Int) * (2513196934420264450228028 : Int) * (136796392173624191640234467884760752850556534485625 : Int) = (186512265729910020080042886183362025158773453052 : Int) * 6108036260242972833659025 * 22396132954224233723416425 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH4) = N3.frac (186512265729910020080042886183362025158773453052) (136796392173624191640234467884760752850556534485625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (136796392173624191640234467884760752850556534485625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (957574745215369341481641275193325269953895741399375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 136796392173624191640234467884760752850556534485625 + (186512265729910020080042886183362025158773453052 : Int) * 7) * (957574745215369341481641275193325269953895741399375 : Int) = (138101978033733561780794768088044287026667948656989 : Int) * 7 * 136796392173624191640234467884760752850556534485625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH4)) = N3.frac (138101978033733561780794768088044287026667948656989) (957574745215369341481641275193325269953895741399375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (957574745215369341481641275193325269953895741399375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (957574745215369341481641275193325269953895741399375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (138101978033733561780794768088044287026667948656989 : Int) * 957574745215369341481641275193325269953895741399375 = (138101978033733561780794768088044287026667948656989 : Int) * 957574745215369341481641275193325269953895741399375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH4)) = q11EdgeS005G016082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 3 2 q11EdgeS005G016082P06LogH4 q11EdgeS005G016082P06LogH3 q11EdgeS005G016082P06LogH4_exact hBridge32
theorem q11EdgeS005G016082P06LogH2_exact : hsum (q11EdgeS005G016082P06LogY ^ 2) 2 4 = q11EdgeS005G016082P06LogH2 := by
  have hBridge1 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge8 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P06LogH2 = N3.frac (1180029236200658260545149839626546708181159383351616831477491915056726070176) (5848901265668402096347484213700166837246077221642434655043307669155098109375) := by simp only [q11EdgeS005G016082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P06LogH3 = N3.frac (138101978033733561780794768088044287026667948656989) (957574745215369341481641275193325269953895741399375) := by simp only [q11EdgeS005G016082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (957574745215369341481641275193325269953895741399375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5848901265668402096347484213700166837246077221642434655043307669155098109375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74213151852715442878609 : Int) * (138101978033733561780794768088044287026667948656989 : Int) * (5848901265668402096347484213700166837246077221642434655043307669155098109375 : Int) = (10248983066977841275652996886513340731943939023129900468830381225706448301 : Int) * 6108036260242972833659025 * 957574745215369341481641275193325269953895741399375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH3) = N3.frac (10248983066977841275652996886513340731943939023129900468830381225706448301) (5848901265668402096347484213700166837246077221642434655043307669155098109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5848901265668402096347484213700166837246077221642434655043307669155098109375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5848901265668402096347484213700166837246077221642434655043307669155098109375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5848901265668402096347484213700166837246077221642434655043307669155098109375 + (10248983066977841275652996886513340731943939023129900468830381225706448301 : Int) * 5) * (5848901265668402096347484213700166837246077221642434655043307669155098109375 : Int) = (1180029236200658260545149839626546708181159383351616831477491915056726070176 : Int) * 5 * 5848901265668402096347484213700166837246077221642434655043307669155098109375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH3)) = N3.frac (1180029236200658260545149839626546708181159383351616831477491915056726070176) (5848901265668402096347484213700166837246077221642434655043307669155098109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5848901265668402096347484213700166837246077221642434655043307669155098109375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5848901265668402096347484213700166837246077221642434655043307669155098109375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1180029236200658260545149839626546708181159383351616831477491915056726070176 : Int) * 5848901265668402096347484213700166837246077221642434655043307669155098109375 = (1180029236200658260545149839626546708181159383351616831477491915056726070176 : Int) * 5848901265668402096347484213700166837246077221642434655043307669155098109375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH3)) = q11EdgeS005G016082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 2 3 q11EdgeS005G016082P06LogH3 q11EdgeS005G016082P06LogH2 q11EdgeS005G016082P06LogH3_exact hBridge32
theorem q11EdgeS005G016082P06LogH1_exact : hsum (q11EdgeS005G016082P06LogY ^ 2) 1 5 = q11EdgeS005G016082P06LogH1 := by
  have hBridge1 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge8 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P06LogH1 = N3.frac (11996007359991342355566371093752568018995316745151233135144189785002393235006605963972701273885218309) (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375) := by simp only [q11EdgeS005G016082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P06LogH2 = N3.frac (1180029236200658260545149839626546708181159383351616831477491915056726070176) (5848901265668402096347484213700166837246077221642434655043307669155098109375) := by simp only [q11EdgeS005G016082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5848901265668402096347484213700166837246077221642434655043307669155098109375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74213151852715442878609 : Int) * (1180029236200658260545149839626546708181159383351616831477491915056726070176 : Int) * (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 : Int) = (87573688896803270545785563886563454555494763316523342384042313108533729498238404575125893583265184 : Int) * 6108036260242972833659025 * 5848901265668402096347484213700166837246077221642434655043307669155098109375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH2) = N3.frac (87573688896803270545785563886563454555494763316523342384042313108533729498238404575125893583265184) (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 + (87573688896803270545785563886563454555494763316523342384042313108533729498238404575125893583265184 : Int) * 3) * (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 : Int) = (11996007359991342355566371093752568018995316745151233135144189785002393235006605963972701273885218309 : Int) * 3 * 35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH2)) = N3.frac (11996007359991342355566371093752568018995316745151233135144189785002393235006605963972701273885218309) (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11996007359991342355566371093752568018995316745151233135144189785002393235006605963972701273885218309 : Int) * 35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 = (11996007359991342355566371093752568018995316745151233135144189785002393235006605963972701273885218309 : Int) * 35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH2)) = q11EdgeS005G016082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 1 4 q11EdgeS005G016082P06LogH2 q11EdgeS005G016082P06LogH1 q11EdgeS005G016082P06LogH2_exact hBridge32
theorem q11EdgeS005G016082P06LogH0_exact : hsum (q11EdgeS005G016082P06LogY ^ 2) 0 6 = q11EdgeS005G016082P06LogH0 := by
  have hBridge1 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge8 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P06LogH0 = N3.frac (219101695513064683056074448837745308003078468140837103942701972229907404283122147575350318566913661257034822423826288700861556) (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375) := by simp only [q11EdgeS005G016082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P06LogH1 = N3.frac (11996007359991342355566371093752568018995316745151233135144189785002393235006605963972701273885218309) (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375) := by simp only [q11EdgeS005G016082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74213151852715442878609 : Int) * (11996007359991342355566371093752568018995316745151233135144189785002393235006605963972701273885218309 : Int) * (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 : Int) = (890261515833329577676413431957427090258528527164242931367750533107143464397025895659442234821473165128869740172445351252181 : Int) * 6108036260242972833659025 * 35725301013283617255061756589598013693319465945504129378280442415681578516525102678192726140905859375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH1) = N3.frac (890261515833329577676413431957427090258528527164242931367750533107143464397025895659442234821473165128869740172445351252181) (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 + (890261515833329577676413431957427090258528527164242931367750533107143464397025895659442234821473165128869740172445351252181 : Int) * 1) * (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 : Int) = (219101695513064683056074448837745308003078468140837103942701972229907404283122147575350318566913661257034822423826288700861556 : Int) * 1 * 218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH1)) = N3.frac (219101695513064683056074448837745308003078468140837103942701972229907404283122147575350318566913661257034822423826288700861556) (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (219101695513064683056074448837745308003078468140837103942701972229907404283122147575350318566913661257034822423826288700861556 : Int) * 218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 = (219101695513064683056074448837745308003078468140837103942701972229907404283122147575350318566913661257034822423826288700861556 : Int) * 218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P06LogY ^ 2) * q11EdgeS005G016082P06LogH1)) = q11EdgeS005G016082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 0 5 q11EdgeS005G016082P06LogH1 q11EdgeS005G016082P06LogH0 q11EdgeS005G016082P06LogH1_exact hBridge32
theorem q11EdgeS005G016082P06LogP0_exact : (q11EdgeS005G016082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P06LogP0 := by
  have hBridge1 : q11EdgeS005G016082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082P06LogP1_exact : (q11EdgeS005G016082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P06LogP1 := by
  have hBridge1 : q11EdgeS005G016082P06LogP1 = N3.frac (74213151852715442878609) (6108036260242972833659025) := by simp only [q11EdgeS005G016082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge10 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (74213151852715442878609 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 1 * 6108036260242972833659025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P06LogP0 * (q11EdgeS005G016082P06LogY ^ 2)) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (74213151852715442878609 : Int) * 6108036260242972833659025 = (74213151852715442878609 : Int) * 6108036260242972833659025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P06LogP0 * (q11EdgeS005G016082P06LogY ^ 2)) = q11EdgeS005G016082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 0 q11EdgeS005G016082P06LogP0 q11EdgeS005G016082P06LogP1 q11EdgeS005G016082P06LogP0_exact hBridge19
theorem q11EdgeS005G016082P06LogP2_exact : (q11EdgeS005G016082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P06LogP2 := by
  have hBridge1 : q11EdgeS005G016082P06LogP2 = N3.frac (5507591907914201571887795297580288332309774881) (37308106956442961356427582150389296231969963950625) := by simp only [q11EdgeS005G016082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P06LogP1 = N3.frac (74213151852715442878609) (6108036260242972833659025) := by simp only [q11EdgeS005G016082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge10 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge9.trans hBridge8
  have hInt11 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37308106956442961356427582150389296231969963950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (74213151852715442878609 : Int) * (74213151852715442878609 : Int) * (37308106956442961356427582150389296231969963950625 : Int) = (5507591907914201571887795297580288332309774881 : Int) * 6108036260242972833659025 * 6108036260242972833659025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P06LogP1 * (q11EdgeS005G016082P06LogY ^ 2)) = N3.frac (5507591907914201571887795297580288332309774881) (37308106956442961356427582150389296231969963950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37308106956442961356427582150389296231969963950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37308106956442961356427582150389296231969963950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5507591907914201571887795297580288332309774881 : Int) * 37308106956442961356427582150389296231969963950625 = (5507591907914201571887795297580288332309774881 : Int) * 37308106956442961356427582150389296231969963950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P06LogP1 * (q11EdgeS005G016082P06LogY ^ 2)) = q11EdgeS005G016082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 1 q11EdgeS005G016082P06LogP1 q11EdgeS005G016082P06LogP2 q11EdgeS005G016082P06LogP1_exact hBridge19
theorem q11EdgeS005G016082P06LogP3_exact : (q11EdgeS005G016082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P06LogP3 := by
  have hBridge1 : q11EdgeS005G016082P06LogP3 = N3.frac (408735754604823409250647817546400743085704536404352150934771400420529) (227879270090976705052499384949357149503093917726328622923765233863185640625) := by simp only [q11EdgeS005G016082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P06LogP2 = N3.frac (5507591907914201571887795297580288332309774881) (37308106956442961356427582150389296231969963950625) := by simp only [q11EdgeS005G016082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge10 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge9.trans hBridge8
  have hInt11 : (37308106956442961356427582150389296231969963950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (227879270090976705052499384949357149503093917726328622923765233863185640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5507591907914201571887795297580288332309774881 : Int) * (74213151852715442878609 : Int) * (227879270090976705052499384949357149503093917726328622923765233863185640625 : Int) = (408735754604823409250647817546400743085704536404352150934771400420529 : Int) * 37308106956442961356427582150389296231969963950625 * 6108036260242972833659025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P06LogP2 * (q11EdgeS005G016082P06LogY ^ 2)) = N3.frac (408735754604823409250647817546400743085704536404352150934771400420529) (227879270090976705052499384949357149503093917726328622923765233863185640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227879270090976705052499384949357149503093917726328622923765233863185640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (227879270090976705052499384949357149503093917726328622923765233863185640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (408735754604823409250647817546400743085704536404352150934771400420529 : Int) * 227879270090976705052499384949357149503093917726328622923765233863185640625 = (408735754604823409250647817546400743085704536404352150934771400420529 : Int) * 227879270090976705052499384949357149503093917726328622923765233863185640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P06LogP2 * (q11EdgeS005G016082P06LogY ^ 2)) = q11EdgeS005G016082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 2 q11EdgeS005G016082P06LogP2 q11EdgeS005G016082P06LogP3 q11EdgeS005G016082P06LogP2_exact hBridge19
theorem q11EdgeS005G016082P06LogP4_exact : (q11EdgeS005G016082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P06LogP4 := by
  have hBridge1 : q11EdgeS005G016082P06LogP4 = N3.frac (30333568624121995007227564700093821156848490177641781357726993223575929036077937460898564161) (1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625) := by simp only [q11EdgeS005G016082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P06LogP3 = N3.frac (408735754604823409250647817546400743085704536404352150934771400420529) (227879270090976705052499384949357149503093917726328622923765233863185640625) := by simp only [q11EdgeS005G016082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge10 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge9.trans hBridge8
  have hInt11 : (227879270090976705052499384949357149503093917726328622923765233863185640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (408735754604823409250647817546400743085704536404352150934771400420529 : Int) * (74213151852715442878609 : Int) * (1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625 : Int) = (30333568624121995007227564700093821156848490177641781357726993223575929036077937460898564161 : Int) * 227879270090976705052499384949357149503093917726328622923765233863185640625 * 6108036260242972833659025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P06LogP3 * (q11EdgeS005G016082P06LogY ^ 2)) = N3.frac (30333568624121995007227564700093821156848490177641781357726993223575929036077937460898564161) (1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30333568624121995007227564700093821156848490177641781357726993223575929036077937460898564161 : Int) * 1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625 = (30333568624121995007227564700093821156848490177641781357726993223575929036077937460898564161 : Int) * 1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P06LogP3 * (q11EdgeS005G016082P06LogY ^ 2)) = q11EdgeS005G016082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 3 q11EdgeS005G016082P06LogP3 q11EdgeS005G016082P06LogP4 q11EdgeS005G016082P06LogP3_exact hBridge19
theorem q11EdgeS005G016082P06LogP5_exact : (q11EdgeS005G016082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P06LogP5 := by
  have hBridge1 : q11EdgeS005G016082P06LogP5 = N3.frac (2251149734536730261299490580231380402809495228491090085467943579486418200423445358286877560641358721295100720932049) (8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625) := by simp only [q11EdgeS005G016082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P06LogP4 = N3.frac (30333568624121995007227564700093821156848490177641781357726993223575929036077937460898564161) (1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625) := by simp only [q11EdgeS005G016082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge10 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge9.trans hBridge8
  have hInt11 : (1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30333568624121995007227564700093821156848490177641781357726993223575929036077937460898564161 : Int) * (74213151852715442878609 : Int) * (8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625 : Int) = (2251149734536730261299490580231380402809495228491090085467943579486418200423445358286877560641358721295100720932049 : Int) * 1391894844673387685262146360633688845194264906967693352400536717494087474669809195254262057437890625 * 6108036260242972833659025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P06LogP4 * (q11EdgeS005G016082P06LogY ^ 2)) = N3.frac (2251149734536730261299490580231380402809495228491090085467943579486418200423445358286877560641358721295100720932049) (8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2251149734536730261299490580231380402809495228491090085467943579486418200423445358286877560641358721295100720932049 : Int) * 8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625 = (2251149734536730261299490580231380402809495228491090085467943579486418200423445358286877560641358721295100720932049 : Int) * 8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P06LogP4 * (q11EdgeS005G016082P06LogY ^ 2)) = q11EdgeS005G016082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 4 q11EdgeS005G016082P06LogP4 q11EdgeS005G016082P06LogP5 q11EdgeS005G016082P06LogP4_exact hBridge19
theorem q11EdgeS005G016082P06LogP6_exact : (q11EdgeS005G016082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P06LogP6 := by
  have hBridge1 : q11EdgeS005G016082P06LogP6 = N3.frac (167064917092374420799639577764141691419064015284138440559154071024849511472901083514698350236674876349893437549989181618856964318044639841) (51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625) := by simp only [q11EdgeS005G016082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P06LogP5 = N3.frac (2251149734536730261299490580231380402809495228491090085467943579486418200423445358286877560641358721295100720932049) (8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625) := by simp only [q11EdgeS005G016082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge10 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge9.trans hBridge8
  have hInt11 : (8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2251149734536730261299490580231380402809495228491090085467943579486418200423445358286877560641358721295100720932049 : Int) * (74213151852715442878609 : Int) * (51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625 : Int) = (167064917092374420799639577764141691419064015284138440559154071024849511472901083514698350236674876349893437549989181618856964318044639841 : Int) * 8501744181710312473184339041783943412187789855078163416026008637537672499430848896611332844107487847736595559103396494140625 * 6108036260242972833659025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P06LogP5 * (q11EdgeS005G016082P06LogY ^ 2)) = N3.frac (167064917092374420799639577764141691419064015284138440559154071024849511472901083514698350236674876349893437549989181618856964318044639841) (51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (167064917092374420799639577764141691419064015284138440559154071024849511472901083514698350236674876349893437549989181618856964318044639841 : Int) * 51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625 = (167064917092374420799639577764141691419064015284138440559154071024849511472901083514698350236674876349893437549989181618856964318044639841 : Int) * 51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P06LogP5 * (q11EdgeS005G016082P06LogY ^ 2)) = q11EdgeS005G016082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06LogY ^ 2) 5 q11EdgeS005G016082P06LogP5 q11EdgeS005G016082P06LogP6 q11EdgeS005G016082P06LogP5_exact hBridge19
def q11EdgeS005G016082P06LogPositive : QI := ⟨((243381572211 : Rat) / 1099511627776), ((243381572215 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P06LogPositive_exact : logPos q11EdgeS005G016082P06LogArgument q11EdgeS005G016082P06LogK = q11EdgeS005G016082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082P06LogArgument q11EdgeS005G016082P06LogK q11EdgeS005G016082P06LogDown q11EdgeS005G016082P06LogUp q11EdgeS005G016082P06LogY q11EdgeS005G016082P06LogH0 q11EdgeS005G016082P06LogP6 q11EdgeS005G016082P06LogPositive
    q11EdgeS005G016082P06LogDown_exact q11EdgeS005G016082P06LogUp_exact q11EdgeS005G016082P06LogY_exact q11EdgeS005G016082P06LogH0_exact q11EdgeS005G016082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P06LogDown = N3.frac (1371932537129) (1099511627776) := by simp only [q11EdgeS005G016082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P06LogUp = N3.frac (685966268565) (549755813888) := by simp only [q11EdgeS005G016082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P06LogY = N3.frac (272420909353) (2471444164905) := by simp only [q11EdgeS005G016082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082P06LogH0 = N3.frac (219101695513064683056074448837745308003078468140837103942701972229907404283122147575350318566913661257034822423826288700861556) (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375) := by simp only [q11EdgeS005G016082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P06LogP6 = N3.frac (167064917092374420799639577764141691419064015284138440559154071024849511472901083514698350236674876349893437549989181618856964318044639841) (51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625) := by simp only [q11EdgeS005G016082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1371932537129 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2471444164905 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2471444164905 ≤ (272420909353 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G016082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (272420909353 : Int) * (219101695513064683056074448837745308003078468140837103942701972229907404283122147575350318566913661257034822423826288700861556 : Int) * (539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375 : Int) = (59687883132453200850044532442846850756407704814341083130713852882737928257795942512451197871536859378280031393085633141595814080078533268 : Int) * 2471444164905 * 218211433997231353478398035405787880912819939613672861011334221696800260818725121679690876332092188091905952683653843349609375 := by decide +kernel
  have hBridge21 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogH0) = N3.frac (59687883132453200850044532442846850756407704814341083130713852882737928257795942512451197871536859378280031393085633141595814080078533268) (539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (59687883132453200850044532442846850756407704814341083130713852882737928257795942512451197871536859378280031393085633141595814080078533268 : Int) * (539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375 : Int) = (119375766264906401700089064885693701512815409628682166261427705765475856515591885024902395743073718756560062786171266283191628160157066536 : Int) * 1 * 539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogH0)) = N3.frac (119375766264906401700089064885693701512815409628682166261427705765475856515591885024902395743073718756560062786171266283191628160157066536) (539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (128339529474968833128623379801842282957668759298686837051006450290227812639677345796921205417928879347358825572082429581487998775663375842645301368666920166015625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (272420909353 : Int) * (167064917092374420799639577764141691419064015284138440559154071024849511472901083514698350236674876349893437549989181618856964318044639841 : Int) * (128339529474968833128623379801842282957668759298686837051006450290227812639677345796921205417928879347358825572082429581487998775663375842645301368666920166015625 : Int) = (45511976635288192416194491189156438131920936043824484654268089817021452575425519588093121912963852586246803662015169251921286871958794292332593332873 : Int) * 2471444164905 * 51928961737196310277014503897626455513286205505860184615606384872024984308119993196849181001679457946612511910424089314992996113504231431191650390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) = N3.frac (45511976635288192416194491189156438131920936043824484654268089817021452575425519588093121912963852586246803662015169251921286871958794292332593332873) (128339529474968833128623379801842282957668759298686837051006450290227812639677345796921205417928879347358825572082429581487998775663375842645301368666920166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2471444164905 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (272420909353 : Int) * (272420909353 : Int) * (6108036260242972833659025 : Int) = (74213151852715442878609 : Int) * 2471444164905 * 2471444164905 := by decide +kernel
  have hBridge36 : (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) = N3.frac (74213151852715442878609) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G016082P06LogY ^ 2) = (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogY) := pow_two q11EdgeS005G016082P06LogY
  have hBridge38 : (q11EdgeS005G016082P06LogY ^ 2) = N3.frac (74213151852715442878609) (6108036260242972833659025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6108036260242972833659025 - (74213151852715442878609 : Int) * 1) * (6108036260242972833659025 : Int) = (6033823108390257390780416 : Int) * 1 * 6108036260242972833659025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2)) = N3.frac (6033823108390257390780416) (6108036260242972833659025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (128339529474968833128623379801842282957668759298686837051006450290227812639677345796921205417928879347358825572082429581487998775663375842645301368666920166015625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6108036260242972833659025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (126780193448818091981017909897343332469267823083032380516376088687112939232196881559804204345686842491175727629343479182269056163125240346745551139635200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6033823108390257390780416 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (45511976635288192416194491189156438131920936043824484654268089817021452575425519588093121912963852586246803662015169251921286871958794292332593332873 : Int) * 6108036260242972833659025 * (126780193448818091981017909897343332469267823083032380516376088687112939232196881559804204345686842491175727629343479182269056163125240346745551139635200000000000 : Int) = (45511976635288192416194491189156438131920936043824484654268089817021452575425519588093121912963852586246803662015169251921286871958794292332593332873 : Int) * 128339529474968833128623379801842282957668759298686837051006450290227812639677345796921205417928879347358825572082429581487998775663375842645301368666920166015625 * (6033823108390257390780416 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) / ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2))) = N3.frac (45511976635288192416194491189156438131920936043824484654268089817021452575425519588093121912963852586246803662015169251921286871958794292332593332873) (126780193448818091981017909897343332469267823083032380516376088687112939232196881559804204345686842491175727629343479182269056163125240346745551139635200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (126780193448818091981017909897343332469267823083032380516376088687112939232196881559804204345686842491175727629343479182269056163125240346745551139635200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (45511976635288192416194491189156438131920936043824484654268089817021452575425519588093121912963852586246803662015169251921286871958794292332593332873 : Int) * (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 : Int) = (45511976635288192416194491189156438131920936043824484654268089817021452575425519588093121912963852586246803662015169251921286871958794292332593332873 : Int) * 1 * 126780193448818091981017909897343332469267823083032380516376088687112939232196881559804204345686842491175727629343479182269056163125240346745551139635200000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) / ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2)))) = N3.frac (45511976635288192416194491189156438131920936043824484654268089817021452575425519588093121912963852586246803662015169251921286871958794292332593332873) (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G016082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G016082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G016082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G016082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((685966268565 : Int) * 1099511627776 - (1371932537129 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G016082P06LogUp - q11EdgeS005G016082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1371932537129 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1371932537129 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1371932537129 : Int) = (1 : Int) * 1099511627776 * (1371932537129 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G016082P06LogUp - q11EdgeS005G016082P06LogDown) / q11EdgeS005G016082P06LogDown) = N3.frac (1) (1371932537129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((119375766264906401700089064885693701512815409628682166261427705765475856515591885024902395743073718756560062786171266283191628160157066536 : Int) * 63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 - (45511976635288192416194491189156438131920936043824484654268089817021452575425519588093121912963852586246803662015169251921286871958794292332593332873 : Int) * 539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375) * (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 : Int) = (14031667345493183564275420852244290257195681679589353416858698544917059973507750023820565784423394261694667736340120289651552799908570276719735822849865554935159 : Int) * 539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375 * 63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) / ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2))))) = N3.frac (14031667345493183564275420852244290257195681679589353416858698544917059973507750023820565784423394261694667736340120289651552799908570276719735822849865554935159) (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G016082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((14031667345493183564275420852244290257195681679589353416858698544917059973507750023820565784423394261694667736340120289651552799908570276719735822849865554935159 : Int) * 1 + (0 : Int) * 63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000) * (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 : Int) = (14031667345493183564275420852244290257195681679589353416858698544917059973507750023820565784423394261694667736340120289651552799908570276719735822849865554935159 : Int) * 63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) / ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2))))) + ((q11EdgeS005G016082P06LogK : Rat) * L2.lo)) = N3.frac (14031667345493183564275420852244290257195681679589353416858698544917059973507750023820565784423394261694667736340120289651552799908570276719735822849865554935159) (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((119375766264906401700089064885693701512815409628682166261427705765475856515591885024902395743073718756560062786171266283191628160157066536 : Int) * 63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 + (45511976635288192416194491189156438131920936043824484654268089817021452575425519588093121912963852586246803662015169251921286871958794292332593332873 : Int) * 539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375) * (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 : Int) = (2806333469116841503509199447415335847914798911170639057789269502845119230628358585794283364719916101104119088302522779395116627682482570092730682286906148320181 : Int) * 539297375268009968479502299570650052146153864767146252302019039281296652709720299936408128755115207250274692620051316521269029754833984375 * 63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) / ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2))))) = N3.frac (2806333469116841503509199447415335847914798911170639057789269502845119230628358585794283364719916101104119088302522779395116627682482570092730682286906148320181) (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1371932537129 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2806333469116841503509199447415335847914798911170639057789269502845119230628358585794283364719916101104119088302522779395116627682482570092730682286906148320181 : Int) * 1371932537129 + (1 : Int) * 12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000) * (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 : Int) = (2806333469126082496780933275436682736617519855971932724045496178446285738800590100097236165678888844755041918131252563150531859017416891848018272297786148320181 : Int) * 12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 * 1371932537129 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) / ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2))))) + ((q11EdgeS005G016082P06LogUp - q11EdgeS005G016082P06LogDown) / q11EdgeS005G016082P06LogDown)) = N3.frac (2806333469126082496780933275436682736617519855971932724045496178446285738800590100097236165678888844755041918131252563150531859017416891848018272297786148320181) (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G016082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2806333469126082496780933275436682736617519855971932724045496178446285738800590100097236165678888844755041918131252563150531859017416891848018272297786148320181 : Int) * 1 + (0 : Int) * 12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000) * (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 : Int) = (2806333469126082496780933275436682736617519855971932724045496178446285738800590100097236165678888844755041918131252563150531859017416891848018272297786148320181 : Int) * 12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) / ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2))))) + ((q11EdgeS005G016082P06LogUp - q11EdgeS005G016082P06LogDown) / q11EdgeS005G016082P06LogDown)) + ((q11EdgeS005G016082P06LogK : Rat) * L2.hi)) = N3.frac (2806333469126082496780933275436682736617519855971932724045496178446285738800590100097236165678888844755041918131252563150531859017416891848018272297786148320181) (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 : Nat) := by decide +kernel
  have hInt113 : (243381572211 : Int) * 63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 ≤ (14031667345493183564275420852244290257195681679589353416858698544917059973507750023820565784423394261694667736340120289651552799908570276719735822849865554935159 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (14031667345493183564275420852244290257195681679589353416858698544917059973507750023820565784423394261694667736340120289651552799908570276719735822849865554935159 : Int) * 1099511627776 < ((243381572211 : Int)+1) * 63390096724409045990508954948671666234633911541516190258188044343556469616098440779902102172843421245587863814671739591134528081562620173372775569817600000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) / ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2))))) + ((q11EdgeS005G016082P06LogK : Rat) * L2.lo))) = N3.frac (243381572211) 1099511627776 := root129_rdn_cert (243381572211 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 : Nat) := by decide +kernel
  have hInt117 : ((243381572215 : Int)-1) * 12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 < (2806333469126082496780933275436682736617519855971932724045496178446285738800590100097236165678888844755041918131252563150531859017416891848018272297786148320181 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2806333469126082496780933275436682736617519855971932724045496178446285738800590100097236165678888844755041918131252563150531859017416891848018272297786148320181 : Int) * 1099511627776 ≤ (243381572215 : Int) * 12678019344881809198101790989734333246926782308303238051637608868711293923219688155980420434568684249117572762934347918226905616312524034674555113963520000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) / ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2))))) + ((q11EdgeS005G016082P06LogUp - q11EdgeS005G016082P06LogDown) / q11EdgeS005G016082P06LogDown)) + ((q11EdgeS005G016082P06LogK : Rat) * L2.hi))) = N3.frac (243381572215) 1099511627776 := root129_rup_cert (243381572215 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G016082P06LogPositive.lo = N3.frac (243381572211) (1099511627776) := by simp only [q11EdgeS005G016082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G016082P06LogPositive.hi = N3.frac (243381572215) (1099511627776) := by simp only [q11EdgeS005G016082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (243381572211 : Int) * 1099511627776 = (243381572211 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) / ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2))))) + ((q11EdgeS005G016082P06LogK : Rat) * L2.lo))) = q11EdgeS005G016082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (243381572215 : Int) * 1099511627776 = (243381572215 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P06LogY * q11EdgeS005G016082P06LogP6) / ((1 : Rat) - (q11EdgeS005G016082P06LogY ^ 2))))) + ((q11EdgeS005G016082P06LogUp - q11EdgeS005G016082P06LogDown) / q11EdgeS005G016082P06LogDown)) + ((q11EdgeS005G016082P06LogK : Rat) * L2.hi))) = q11EdgeS005G016082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G016082P06LogValue : QI := ⟨((243381572211 : Rat) / 1099511627776), ((243381572215 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P06LogValue_exact : logI q11EdgeS005G016082P06LogArgument = q11EdgeS005G016082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082P06LogArgument q11EdgeS005G016082P06LogK q11EdgeS005G016082P06LogPositive q11EdgeS005G016082P06LogValue q11EdgeS005G016082P06LogK_exact q11EdgeS005G016082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P06LogArgument = N3.frac (35273726484779039818953817543426791183441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (35273726484779039818953817543426791183441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P06LogPositive.lo = N3.frac (243381572211) (1099511627776) := by simp only [q11EdgeS005G016082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082P06LogPositive.hi = N3.frac (243381572215) (1099511627776) := by simp only [q11EdgeS005G016082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082P06LogValue.lo = N3.frac (243381572211) (1099511627776) := by simp only [q11EdgeS005G016082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082P06LogValue.hi = N3.frac (243381572215) (1099511627776) := by simp only [q11EdgeS005G016082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (243381572211 : Int) * 1099511627776 = (243381572211 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082P06LogPositive.lo = q11EdgeS005G016082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (243381572215 : Int) * 1099511627776 = (243381572215 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082P06LogPositive.hi = q11EdgeS005G016082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082P06AtanMagnitude : Rat := ((21853119089550901757 : Rat) / 58666379885000000000)
def q11EdgeS005G016082P06AtanReduced : Rat := ((21853119089550901757 : Rat) / 58666379885000000000)
def q11EdgeS005G016082P06AtanRatio : Rat := ((28746096473203607028 : Rat) / 256518638629550901757)
def q11EdgeS005G016082P06AtanDown : Rat := ((30803480299 : Rat) / 274877906944)
def q11EdgeS005G016082P06AtanUp : Rat := ((123213921197 : Rat) / 1099511627776)
def q11EdgeS005G016082P06AtanIndex : Nat := 1
theorem q11EdgeS005G016082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082P06AtanArgument = q11EdgeS005G016082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082P06AtanArgument = N3.frac (-21853119089550901757) (58666379885000000000) := by simp only [q11EdgeS005G016082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-21853119089550901757 : Int) * 1 < (0 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G016082P06AtanArgument) = N3.frac (21853119089550901757) (58666379885000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-21853119089550901757) (58666379885000000000))
  have hBridge8 : q11EdgeS005G016082P06AtanMagnitude = N3.frac (21853119089550901757) (58666379885000000000) := by simp only [q11EdgeS005G016082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21853119089550901757 : Int) * 58666379885000000000 = (21853119089550901757 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G016082P06AtanArgument) = q11EdgeS005G016082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G016082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082P06AtanMagnitude = q11EdgeS005G016082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G016082P06AtanMagnitude = N3.frac (21853119089550901757) (58666379885000000000) := by simp only [q11EdgeS005G016082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (21853119089550901757 : Int) * 1 ≤ (1 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P06AtanReduced = N3.frac (21853119089550901757) (58666379885000000000) := by simp only [q11EdgeS005G016082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21853119089550901757 : Int) * 58666379885000000000 = (21853119089550901757 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P06AtanMagnitude = q11EdgeS005G016082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P06AtanIndex_exact : atIdx q11EdgeS005G016082P06AtanReduced = q11EdgeS005G016082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G016082P06AtanReduced = N3.frac (21853119089550901757) (58666379885000000000) := by simp only [q11EdgeS005G016082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 58666379885000000000 ≤ (21853119089550901757 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (21853119089550901757 : Int) * 8 < (3 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G016082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G016082P06AtanIndex]
theorem q11EdgeS005G016082P06AtanRatio_exact : (q11EdgeS005G016082P06AtanReduced - (q11EdgeS005G016082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082P06AtanReduced * ((q11EdgeS005G016082P06AtanIndex : Rat) / 4)) = q11EdgeS005G016082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G016082P06AtanReduced = N3.frac (21853119089550901757) (58666379885000000000) := by simp only [q11EdgeS005G016082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G016082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G016082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((21853119089550901757 : Int) * 4 - (1 : Int) * 58666379885000000000) * (58666379885000000000 : Int) = (7186524118300901757 : Int) * 58666379885000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082P06AtanReduced - ((q11EdgeS005G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (7186524118300901757) (58666379885000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (234665519540000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21853119089550901757 : Int) * (1 : Int) * (234665519540000000000 : Int) = (21853119089550901757 : Int) * 58666379885000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P06AtanReduced * ((q11EdgeS005G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (21853119089550901757) (234665519540000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (234665519540000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (234665519540000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 234665519540000000000 + (21853119089550901757 : Int) * 1) * (234665519540000000000 : Int) = (256518638629550901757 : Int) * 1 * 234665519540000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082P06AtanReduced * ((q11EdgeS005G016082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (256518638629550901757) (234665519540000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (234665519540000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (256518638629550901757 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (256518638629550901757 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (7186524118300901757 : Int) * 234665519540000000000 * (256518638629550901757 : Int) = (28746096473203607028 : Int) * 58666379885000000000 * (256518638629550901757 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082P06AtanReduced - ((q11EdgeS005G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P06AtanReduced * ((q11EdgeS005G016082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (28746096473203607028) (256518638629550901757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082P06AtanRatio = N3.frac (28746096473203607028) (256518638629550901757) := by simp only [q11EdgeS005G016082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (256518638629550901757 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (256518638629550901757 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (28746096473203607028 : Int) * 256518638629550901757 = (28746096473203607028 : Int) * 256518638629550901757 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082P06AtanReduced - ((q11EdgeS005G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P06AtanReduced * ((q11EdgeS005G016082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082P06AtanDown_exact : rdn q11EdgeS005G016082P06AtanRatio = q11EdgeS005G016082P06AtanDown := by
  have hBridge1 : q11EdgeS005G016082P06AtanRatio = N3.frac (28746096473203607028) (256518638629550901757) := by simp only [q11EdgeS005G016082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (256518638629550901757 : Nat) := by decide +kernel
  have hInt3 : (123213921196 : Int) * 256518638629550901757 ≤ (28746096473203607028 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (28746096473203607028 : Int) * 1099511627776 < ((123213921196 : Int)+1) * 256518638629550901757 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082P06AtanRatio) = N3.frac (123213921196) 1099511627776 := root129_rdn_cert (123213921196 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (123213921196 : Int) * 274877906944 = (30803480299 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082P06AtanRatio) = q11EdgeS005G016082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082P06AtanUp_exact : rup q11EdgeS005G016082P06AtanRatio = q11EdgeS005G016082P06AtanUp := by
  have hBridge1 : q11EdgeS005G016082P06AtanRatio = N3.frac (28746096473203607028) (256518638629550901757) := by simp only [q11EdgeS005G016082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (256518638629550901757 : Nat) := by decide +kernel
  have hInt3 : ((123213921197 : Int)-1) * 256518638629550901757 < (28746096473203607028 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (28746096473203607028 : Int) * 1099511627776 ≤ (123213921197 : Int) * 256518638629550901757 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082P06AtanRatio) = N3.frac (123213921197) 1099511627776 := root129_rup_cert (123213921197 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P06AtanUp = N3.frac (123213921197) (1099511627776) := by simp only [q11EdgeS005G016082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (123213921197 : Int) * 1099511627776 = (123213921197 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082P06AtanRatio) = q11EdgeS005G016082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082P06AtanH0 : Rat := ((8497544633761362751551347090885851880968165596429663483776022785156992111605517374417558487491964708813558483279775293 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G016082P06AtanH1 : Rat := ((37363301682753206843798835982324229111988576467103682505841377475393029985674456210598956582747 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G016082P06AtanH2 : Rat := ((296276394295438027388077939687531402998913660071481318759365046207955533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G016082P06AtanH3 : Rat := ((559726414092570965950192963642744717954562097295 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G016082P06AtanH4 : Rat := ((822596811398279627445887 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G016082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P06AtanP1 : Rat := ((948854398530881129401 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G016082P06AtanP2 : Rat := ((900324669611400193176526684750081306618801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G016082P06AtanP3 : Rat := ((854277022866639401664479253528018238805373285821164851460468201 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G016082P06AtanP4 : Rat := ((810584510710876914470195088250862747492180444697446805795416351710735760851126677601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G016082P06AtanP5 : Rat := ((769126678369017687252861767133864493255739766562054815947099675563636995444686210474162110826139689247001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G016082P06AtanP6 : Rat := ((729789231797888739154650212286763435167108661179198726826697818144197553236740765927223691862920034628913374540837066132176401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G016082P06AtanH6_exact : hsum (-q11EdgeS005G016082P06AtanDown ^ 2) 6 0 = q11EdgeS005G016082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge8 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (-948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082P06AtanH5_exact : hsum (-q11EdgeS005G016082P06AtanDown ^ 2) 5 1 = q11EdgeS005G016082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge8 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (-948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-948854398530881129401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH6)) = q11EdgeS005G016082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P06AtanDown ^ 2) 5 0 q11EdgeS005G016082P06AtanH6 q11EdgeS005G016082P06AtanH5 q11EdgeS005G016082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bb5d2df17315a483 : q11EdgeS005G016082P06AtanH4 = N3.frac (822596811398279627445887) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanH4_exact : hsum (-q11EdgeS005G016082P06AtanDown ^ 2) 4 2 = q11EdgeS005G016082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge8 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (-948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P06AtanH4 = N3.frac (822596811398279627445887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bb5d2df17315a483
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-948854398530881129401 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-948854398530881129401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH5) = N3.frac (-948854398530881129401) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-948854398530881129401 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822596811398279627445887 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH5)) = N3.frac (822596811398279627445887) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822596811398279627445887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822596811398279627445887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH5)) = q11EdgeS005G016082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P06AtanDown ^ 2) 4 1 q11EdgeS005G016082P06AtanH5 q11EdgeS005G016082P06AtanH4 q11EdgeS005G016082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80ae42c62bd52c56 : q11EdgeS005G016082P06AtanH3 = N3.frac (559726414092570965950192963642744717954562097295) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanH3_exact : hsum (-q11EdgeS005G016082P06AtanDown ^ 2) 3 3 = q11EdgeS005G016082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge8 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (-948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P06AtanH3 = N3.frac (559726414092570965950192963642744717954562097295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_80ae42c62bd52c56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P06AtanH4 = N3.frac (822596811398279627445887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bb5d2df17315a483
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-948854398530881129401 : Int) * (822596811398279627445887 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-780524602712735278412611465607908007572223687 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH4) = N3.frac (-780524602712735278412611465607908007572223687) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-780524602712735278412611465607908007572223687 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559726414092570965950192963642744717954562097295 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH4)) = N3.frac (559726414092570965950192963642744717954562097295) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559726414092570965950192963642744717954562097295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559726414092570965950192963642744717954562097295 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH4)) = q11EdgeS005G016082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P06AtanDown ^ 2) 3 2 q11EdgeS005G016082P06AtanH4 q11EdgeS005G016082P06AtanH3 q11EdgeS005G016082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f8ffd68c731edc0f : q11EdgeS005G016082P06AtanH2 = N3.frac (296276394295438027388077939687531402998913660071481318759365046207955533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanH2_exact : hsum (-q11EdgeS005G016082P06AtanDown ^ 2) 2 4 = q11EdgeS005G016082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge8 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (-948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P06AtanH2 = N3.frac (296276394295438027388077939687531402998913660071481318759365046207955533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f8ffd68c731edc0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P06AtanH3 = N3.frac (559726414092570965950192963642744717954562097295) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_80ae42c62bd52c56
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-948854398530881129401 : Int) * (559726414092570965950192963642744717954562097295 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-531098869985653331037984719468452382074999457129709782222356847070295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH3) = N3.frac (-531098869985653331037984719468452382074999457129709782222356847070295) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-531098869985653331037984719468452382074999457129709782222356847070295 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296276394295438027388077939687531402998913660071481318759365046207955533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH3)) = N3.frac (296276394295438027388077939687531402998913660071481318759365046207955533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296276394295438027388077939687531402998913660071481318759365046207955533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296276394295438027388077939687531402998913660071481318759365046207955533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH3)) = q11EdgeS005G016082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P06AtanDown ^ 2) 2 3 q11EdgeS005G016082P06AtanH3 q11EdgeS005G016082P06AtanH2 q11EdgeS005G016082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9dff60cd8ed66b16 : q11EdgeS005G016082P06AtanH1 = N3.frac (37363301682753206843798835982324229111988576467103682505841377475393029985674456210598956582747) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanH1_exact : hsum (-q11EdgeS005G016082P06AtanDown ^ 2) 1 5 = q11EdgeS005G016082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge8 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (-948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P06AtanH1 = N3.frac (37363301682753206843798835982324229111988576467103682505841377475393029985674456210598956582747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9dff60cd8ed66b16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P06AtanH2 = N3.frac (296276394295438027388077939687531402998913660071481318759365046207955533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f8ffd68c731edc0f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-948854398530881129401 : Int) * (296276394295438027388077939687531402998913660071481318759365046207955533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-281123159908096030442040339481079304242559447842819405914498028675936433952006119670226925733 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH2) = N3.frac (-281123159908096030442040339481079304242559447842819405914498028675936433952006119670226925733) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-281123159908096030442040339481079304242559447842819405914498028675936433952006119670226925733 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37363301682753206843798835982324229111988576467103682505841377475393029985674456210598956582747 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH2)) = N3.frac (37363301682753206843798835982324229111988576467103682505841377475393029985674456210598956582747) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37363301682753206843798835982324229111988576467103682505841377475393029985674456210598956582747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37363301682753206843798835982324229111988576467103682505841377475393029985674456210598956582747 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH2)) = q11EdgeS005G016082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P06AtanDown ^ 2) 1 4 q11EdgeS005G016082P06AtanH2 q11EdgeS005G016082P06AtanH1 q11EdgeS005G016082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_01d94ec211cce360 : q11EdgeS005G016082P06AtanH0 = N3.frac (8497544633761362751551347090885851880968165596429663483776022785156992111605517374417558487491964708813558483279775293) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanH0_exact : hsum (-q11EdgeS005G016082P06AtanDown ^ 2) 0 6 = q11EdgeS005G016082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge8 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (-948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P06AtanH0 = N3.frac (8497544633761362751551347090885851880968165596429663483776022785156992111605517374417558487491964708813558483279775293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_01d94ec211cce360
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P06AtanH1 = N3.frac (37363301682753206843798835982324229111988576467103682505841377475393029985674456210598956582747) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9dff60cd8ed66b16
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-948854398530881129401 : Int) * (37363301682753206843798835982324229111988576467103682505841377475393029985674456210598956582747 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-35452333145316652857832530801499483694415439330509810251529505199972009534347298616843548331549834648626890871044547 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH1) = N3.frac (-35452333145316652857832530801499483694415439330509810251529505199972009534347298616843548331549834648626890871044547) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-35452333145316652857832530801499483694415439330509810251529505199972009534347298616843548331549834648626890871044547 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8497544633761362751551347090885851880968165596429663483776022785156992111605517374417558487491964708813558483279775293 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH1)) = N3.frac (8497544633761362751551347090885851880968165596429663483776022785156992111605517374417558487491964708813558483279775293) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8497544633761362751551347090885851880968165596429663483776022785156992111605517374417558487491964708813558483279775293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8497544633761362751551347090885851880968165596429663483776022785156992111605517374417558487491964708813558483279775293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P06AtanDown ^ 2)) * q11EdgeS005G016082P06AtanH1)) = q11EdgeS005G016082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P06AtanDown ^ 2) 0 5 q11EdgeS005G016082P06AtanH1 q11EdgeS005G016082P06AtanH0 q11EdgeS005G016082P06AtanH1_exact hBridge33
theorem q11EdgeS005G016082P06AtanP0_exact : (q11EdgeS005G016082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G016082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f09dbd5e2e57eb40 : q11EdgeS005G016082P06AtanP1 = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanP1_exact : (q11EdgeS005G016082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G016082P06AtanP1 = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f09dbd5e2e57eb40
  have hBridge2 : q11EdgeS005G016082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge10 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (948854398530881129401 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P06AtanP0 * (q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (948854398530881129401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (948854398530881129401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P06AtanP0 * (q11EdgeS005G016082P06AtanDown ^ 2)) = q11EdgeS005G016082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06AtanDown ^ 2) 0 q11EdgeS005G016082P06AtanP0 q11EdgeS005G016082P06AtanP1 q11EdgeS005G016082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c1042f48784b234b : q11EdgeS005G016082P06AtanP2 = N3.frac (900324669611400193176526684750081306618801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanP2_exact : (q11EdgeS005G016082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G016082P06AtanP2 = N3.frac (900324669611400193176526684750081306618801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c1042f48784b234b
  have hBridge2 : q11EdgeS005G016082P06AtanP1 = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f09dbd5e2e57eb40
  have hBridge3 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge10 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (948854398530881129401 : Int) * (948854398530881129401 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (900324669611400193176526684750081306618801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P06AtanP1 * (q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (900324669611400193176526684750081306618801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (900324669611400193176526684750081306618801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (900324669611400193176526684750081306618801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P06AtanP1 * (q11EdgeS005G016082P06AtanDown ^ 2)) = q11EdgeS005G016082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06AtanDown ^ 2) 1 q11EdgeS005G016082P06AtanP1 q11EdgeS005G016082P06AtanP2 q11EdgeS005G016082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3a07fe16cd4dc0c7 : q11EdgeS005G016082P06AtanP3 = N3.frac (854277022866639401664479253528018238805373285821164851460468201) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanP3_exact : (q11EdgeS005G016082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G016082P06AtanP3 = N3.frac (854277022866639401664479253528018238805373285821164851460468201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3a07fe16cd4dc0c7
  have hBridge2 : q11EdgeS005G016082P06AtanP2 = N3.frac (900324669611400193176526684750081306618801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c1042f48784b234b
  have hBridge3 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge10 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (900324669611400193176526684750081306618801 : Int) * (948854398530881129401 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (854277022866639401664479253528018238805373285821164851460468201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P06AtanP2 * (q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (854277022866639401664479253528018238805373285821164851460468201) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (854277022866639401664479253528018238805373285821164851460468201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (854277022866639401664479253528018238805373285821164851460468201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P06AtanP2 * (q11EdgeS005G016082P06AtanDown ^ 2)) = q11EdgeS005G016082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06AtanDown ^ 2) 2 q11EdgeS005G016082P06AtanP2 q11EdgeS005G016082P06AtanP3 q11EdgeS005G016082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9aed4c39d5bfe607 : q11EdgeS005G016082P06AtanP4 = N3.frac (810584510710876914470195088250862747492180444697446805795416351710735760851126677601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanP4_exact : (q11EdgeS005G016082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G016082P06AtanP4 = N3.frac (810584510710876914470195088250862747492180444697446805795416351710735760851126677601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9aed4c39d5bfe607
  have hBridge2 : q11EdgeS005G016082P06AtanP3 = N3.frac (854277022866639401664479253528018238805373285821164851460468201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3a07fe16cd4dc0c7
  have hBridge3 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge10 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (854277022866639401664479253528018238805373285821164851460468201 : Int) * (948854398530881129401 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (810584510710876914470195088250862747492180444697446805795416351710735760851126677601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P06AtanP3 * (q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (810584510710876914470195088250862747492180444697446805795416351710735760851126677601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (810584510710876914470195088250862747492180444697446805795416351710735760851126677601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (810584510710876914470195088250862747492180444697446805795416351710735760851126677601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P06AtanP3 * (q11EdgeS005G016082P06AtanDown ^ 2)) = q11EdgeS005G016082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06AtanDown ^ 2) 3 q11EdgeS005G016082P06AtanP3 q11EdgeS005G016082P06AtanP4 q11EdgeS005G016082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_58bccc8e6a915b6f : q11EdgeS005G016082P06AtanP5 = N3.frac (769126678369017687252861767133864493255739766562054815947099675563636995444686210474162110826139689247001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanP5_exact : (q11EdgeS005G016082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G016082P06AtanP5 = N3.frac (769126678369017687252861767133864493255739766562054815947099675563636995444686210474162110826139689247001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_58bccc8e6a915b6f
  have hBridge2 : q11EdgeS005G016082P06AtanP4 = N3.frac (810584510710876914470195088250862747492180444697446805795416351710735760851126677601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9aed4c39d5bfe607
  have hBridge3 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge10 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (810584510710876914470195088250862747492180444697446805795416351710735760851126677601 : Int) * (948854398530881129401 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (769126678369017687252861767133864493255739766562054815947099675563636995444686210474162110826139689247001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P06AtanP4 * (q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (769126678369017687252861767133864493255739766562054815947099675563636995444686210474162110826139689247001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (769126678369017687252861767133864493255739766562054815947099675563636995444686210474162110826139689247001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (769126678369017687252861767133864493255739766562054815947099675563636995444686210474162110826139689247001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P06AtanP4 * (q11EdgeS005G016082P06AtanDown ^ 2)) = q11EdgeS005G016082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06AtanDown ^ 2) 4 q11EdgeS005G016082P06AtanP4 q11EdgeS005G016082P06AtanP5 q11EdgeS005G016082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dbd121dc6f892bd4 : q11EdgeS005G016082P06AtanP6 = N3.frac (729789231797888739154650212286763435167108661179198726826697818144197553236740765927223691862920034628913374540837066132176401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanP6_exact : (q11EdgeS005G016082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G016082P06AtanP6 = N3.frac (729789231797888739154650212286763435167108661179198726826697818144197553236740765927223691862920034628913374540837066132176401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dbd121dc6f892bd4
  have hBridge2 : q11EdgeS005G016082P06AtanP5 = N3.frac (769126678369017687252861767133864493255739766562054815947099675563636995444686210474162110826139689247001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_58bccc8e6a915b6f
  have hBridge3 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30803480299 : Int) * (30803480299 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (948854398530881129401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P06AtanDown ^ 2) = (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanDown) := pow_two q11EdgeS005G016082P06AtanDown
  have hBridge10 : (q11EdgeS005G016082P06AtanDown ^ 2) = N3.frac (948854398530881129401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (769126678369017687252861767133864493255739766562054815947099675563636995444686210474162110826139689247001 : Int) * (948854398530881129401 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (729789231797888739154650212286763435167108661179198726826697818144197553236740765927223691862920034628913374540837066132176401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P06AtanP5 * (q11EdgeS005G016082P06AtanDown ^ 2)) = N3.frac (729789231797888739154650212286763435167108661179198726826697818144197553236740765927223691862920034628913374540837066132176401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (729789231797888739154650212286763435167108661179198726826697818144197553236740765927223691862920034628913374540837066132176401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (729789231797888739154650212286763435167108661179198726826697818144197553236740765927223691862920034628913374540837066132176401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P06AtanP5 * (q11EdgeS005G016082P06AtanDown ^ 2)) = q11EdgeS005G016082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P06AtanDown ^ 2) 5 q11EdgeS005G016082P06AtanP5 q11EdgeS005G016082P06AtanP6 q11EdgeS005G016082P06AtanP5_exact hBridge19
def q11EdgeS005G016082P06AtanSeries : QI := ⟨((257108399428309884475746351068807715678936804557694703567190001447803736424016132326023230099604410683102402066516057257271063522181492805033222323728141 : Rat) / (45045 * 2 ^ 494)), ((257108399430561060031436742929610115727078866662222679289331017136074594527797041060260565903515851519222350716394325942754868900593891226750822774837491 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G016082P06AtanShifted : QI := ⟨((78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G016082P06AtanPositive : QI := ⟨((78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G016082P06AtanValue : QI := ⟨((-392058888787 : Rat) / 1099511627776), ((-392058888785 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6c573cae5738af2a : q11EdgeS005G016082P06AtanSeries.lo = N3.frac (257108399428309884475746351068807715678936804557694703567190001447803736424016132326023230099604410683102402066516057257271063522181492805033222323728141) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5844e7927ff8618 : q11EdgeS005G016082P06AtanSeries.hi = N3.frac (257108399430561060031436742929610115727078866662222679289331017136074594527797041060260565903515851519222350716394325942754868900593891226750822774837491) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanSeries_exact : atser q11EdgeS005G016082P06AtanRatio = q11EdgeS005G016082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082P06AtanRatio q11EdgeS005G016082P06AtanDown q11EdgeS005G016082P06AtanUp q11EdgeS005G016082P06AtanH0 q11EdgeS005G016082P06AtanP6 q11EdgeS005G016082P06AtanSeries
    q11EdgeS005G016082P06AtanDown_exact q11EdgeS005G016082P06AtanUp_exact q11EdgeS005G016082P06AtanH0_exact q11EdgeS005G016082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P06AtanDown = N3.frac (30803480299) (274877906944) := by simp only [q11EdgeS005G016082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P06AtanUp = N3.frac (123213921197) (1099511627776) := by simp only [q11EdgeS005G016082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P06AtanH0 = N3.frac (8497544633761362751551347090885851880968165596429663483776022785156992111605517374417558487491964708813558483279775293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_01d94ec211cce360
  have hBridge7 : q11EdgeS005G016082P06AtanP6 = N3.frac (729789231797888739154650212286763435167108661179198726826697818144197553236740765927223691862920034628913374540837066132176401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dbd121dc6f892bd4
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (30803480299 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G016082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (30803480299 : Int) * (8497544633761362751551347090885851880968165596429663483776022785156992111605517374417558487491964708813558483279775293 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (261753948715941307784804351801013300873234981995790723861694423991158516131938963702573469469138972828741720403792879143072452607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanH0) = N3.frac (261753948715941307784804351801013300873234981995790723861694423991158516131938963702573469469138972828741720403792879143072452607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30803480299 : Int) * (729789231797888739154650212286763435167108661179198726826697818144197553236740765927223691862920034628913374540837066132176401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (22480048224108610126344217728411485213643595417425714090412069028431074072291947866209405460065503895304130908446282737571455898196223899 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanP6) = N3.frac (22480048224108610126344217728411485213643595417425714090412069028431074072291947866209405460065503895304130908446282737571455898196223899) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (22480048224108610126344217728411485213643595417425714090412069028431074072291947866209405460065503895304130908446282737571455898196223899 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (22480048224108610126344217728411485213643595417425714090412069028431074072291947866209405460065503895304130908446282737571455898196223899 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanP6) / (13 : Rat)) = N3.frac (22480048224108610126344217728411485213643595417425714090412069028431074072291947866209405460065503895304130908446282737571455898196223899) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((261753948715941307784804351801013300873234981995790723861694423991158516131938963702573469469138972828741720403792879143072452607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (22480048224108610126344217728411485213643595417425714090412069028431074072291947866209405460065503895304130908446282737571455898196223899 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (257108399428309884475746351068807715678936804557694703567190001447803736424016132326023230099604410683102402066516057257271063522181492805033222323728141 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanH0) - ((q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanP6) / (13 : Rat))) = N3.frac (257108399428309884475746351068807715678936804557694703567190001447803736424016132326023230099604410683102402066516057257271063522181492805033222323728141) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((261753948715941307784804351801013300873234981995790723861694423991158516131938963702573469469138972828741720403792879143072452607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (22480048224108610126344217728411485213643595417425714090412069028431074072291947866209405460065503895304130908446282737571455898196223899 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (257108399428465671209939423736983281107794696150225253683432761646450292062383159669344213298317241862940656008510514884466596261552862994407722155348211 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanH0) + ((q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanP6) / (13 : Rat))) = N3.frac (257108399428465671209939423736983281107794696150225253683432761646450292062383159669344213298317241862940656008510514884466596261552862994407722155348211) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((123213921197 : Int) * 274877906944 - (30803480299 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082P06AtanUp - q11EdgeS005G016082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((257108399428465671209939423736983281107794696150225253683432761646450292062383159669344213298317241862940656008510514884466596261552862994407722155348211 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (257108399430561060031436742929610115727078866662222679289331017136074594527797041060260565903515851519222350716394325942754868900593891226750822774837491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanH0) + ((q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P06AtanUp - q11EdgeS005G016082P06AtanDown)) = N3.frac (257108399430561060031436742929610115727078866662222679289331017136074594527797041060260565903515851519222350716394325942754868900593891226750822774837491) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G016082P06AtanSeries.lo = N3.frac (257108399428309884475746351068807715678936804557694703567190001447803736424016132326023230099604410683102402066516057257271063522181492805033222323728141) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c573cae5738af2a
  have hBridge52 : q11EdgeS005G016082P06AtanSeries.hi = N3.frac (257108399430561060031436742929610115727078866662222679289331017136074594527797041060260565903515851519222350716394325942754868900593891226750822774837491) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5844e7927ff8618
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (257108399428309884475746351068807715678936804557694703567190001447803736424016132326023230099604410683102402066516057257271063522181492805033222323728141 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (257108399428309884475746351068807715678936804557694703567190001447803736424016132326023230099604410683102402066516057257271063522181492805033222323728141 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanH0) - ((q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanP6) / (13 : Rat))) = q11EdgeS005G016082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (257108399430561060031436742929610115727078866662222679289331017136074594527797041060260565903515851519222350716394325942754868900593891226750822774837491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (257108399430561060031436742929610115727078866662222679289331017136074594527797041060260565903515851519222350716394325942754868900593891226750822774837491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanH0) + ((q11EdgeS005G016082P06AtanDown * q11EdgeS005G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P06AtanUp - q11EdgeS005G016082P06AtanDown)) = q11EdgeS005G016082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_352342807a88e7ac : q11EdgeS005G016082P06AtanShifted.lo = N3.frac (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_293ba2bae1b3e184 : q11EdgeS005G016082P06AtanShifted.hi = N3.frac (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanShifted_exact : atanS q11EdgeS005G016082P06AtanReduced = q11EdgeS005G016082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082P06AtanReduced q11EdgeS005G016082P06AtanRatio q11EdgeS005G016082P06AtanIndex q11EdgeS005G016082P06AtanSeries q11EdgeS005G016082P06AtanShifted
    q11EdgeS005G016082P06AtanIndex_exact q11EdgeS005G016082P06AtanRatio_exact q11EdgeS005G016082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P06AtanSeries.lo = N3.frac (257108399428309884475746351068807715678936804557694703567190001447803736424016132326023230099604410683102402066516057257271063522181492805033222323728141) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c573cae5738af2a
  have hBridge9 : q11EdgeS005G016082P06AtanSeries.hi = N3.frac (257108399430561060031436742929610115727078866662222679289331017136074594527797041060260565903515851519222350716394325942754868900593891226750822774837491) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5844e7927ff8618
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (257108399428309884475746351068807715678936804557694703567190001447803736424016132326023230099604410683102402066516057257271063522181492805033222323728141 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G016082P06AtanSeries.lo) = N3.frac (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (257108399430561060031436742929610115727078866662222679289331017136074594527797041060260565903515851519222350716394325942754868900593891226750822774837491 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G016082P06AtanSeries.hi) = N3.frac (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082P06AtanShifted.lo = N3.frac (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_352342807a88e7ac
  have hBridge21 : q11EdgeS005G016082P06AtanShifted.hi = N3.frac (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_293ba2bae1b3e184
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G016082P06AtanSeries.lo) = q11EdgeS005G016082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G016082P06AtanSeries.hi) = q11EdgeS005G016082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ae72a63e8e1a6286 : q11EdgeS005G016082P06AtanPositive.lo = N3.frac (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06ed6daaa357f5bf : q11EdgeS005G016082P06AtanPositive.hi = N3.frac (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P06AtanPositive_exact : atanP q11EdgeS005G016082P06AtanMagnitude = q11EdgeS005G016082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082P06AtanMagnitude q11EdgeS005G016082P06AtanReduced q11EdgeS005G016082P06AtanShifted q11EdgeS005G016082P06AtanPositive
    q11EdgeS005G016082P06AtanReduced_exact q11EdgeS005G016082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P06AtanMagnitude = N3.frac (21853119089550901757) (58666379885000000000) := by simp only [q11EdgeS005G016082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (21853119089550901757 : Int) * 1 ≤ (1 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P06AtanShifted.lo = N3.frac (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_352342807a88e7ac
  have hBridge10 : q11EdgeS005G016082P06AtanShifted.hi = N3.frac (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_293ba2bae1b3e184
  have hBridge11 : q11EdgeS005G016082P06AtanPositive.lo = N3.frac (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae72a63e8e1a6286
  have hBridge12 : q11EdgeS005G016082P06AtanPositive.hi = N3.frac (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06ed6daaa357f5bf
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G016082P06AtanShifted.lo = q11EdgeS005G016082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G016082P06AtanShifted.hi = q11EdgeS005G016082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G016082P06AtanValue_exact : atanI q11EdgeS005G016082P06AtanArgument = q11EdgeS005G016082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082P06AtanArgument q11EdgeS005G016082P06AtanMagnitude q11EdgeS005G016082P06AtanPositive q11EdgeS005G016082P06AtanValue
    q11EdgeS005G016082P06AtanMagnitude_exact q11EdgeS005G016082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P06AtanArgument = N3.frac (-21853119089550901757) (58666379885000000000) := by simp only [q11EdgeS005G016082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-21853119089550901757 : Int) * 1 < (0 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P06AtanPositive.lo = N3.frac (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae72a63e8e1a6286
  have hBridge10 : q11EdgeS005G016082P06AtanPositive.hi = N3.frac (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06ed6daaa357f5bf
  have hBridge11 : (-q11EdgeS005G016082P06AtanPositive.hi) = N3.frac (-78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-392058888787 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44698593201817843670073369214235771080180448153859787706772156554896782296130469225531780603080844579962385748025880293376393141446075832686833254060720611697337827328 rfl
  have hInt14 : (-78345853131534021487957395318861502248981651709200017044393190638686577923776725303856517959045126980290198997591749371497689970477933020955031765495301995799253999747 : Int) * 1099511627776 < ((-392058888787 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175018849687219453302714204560816066798640807059177127122057101642485827040020065709341951291442586421435120677542496782132128834293831685472293273939279388302662172671 rfl
  have hBridge15 : (rdn (-q11EdgeS005G016082P06AtanPositive.hi)) = N3.frac (-392058888787) 1099511627776 := root129_rdn_cert (-392058888787 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G016082P06AtanPositive.lo) = N3.frac (-78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-392058888785 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 61034016744305146843970967807494589368457731072643066223240716820177448837102285670612686182120883336782957757682162106891991239367504297782791880650403587280584310783 rfl
  have hInt19 : (-78345853131319332656599610989571235877983954244857618320671355195342827349297431661897431622598678796990433237572551458404291569945560150230909820124244582191158402941 : Int) * 1099511627776 ≤ (-392058888785 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 158683426144732150128816605967557248510363524140393848605588541377205160499048249264261045712402547664614548667886214968616530736372403220376334647349596412719415689216 rfl
  have hBridge20 : (rup (-q11EdgeS005G016082P06AtanPositive.lo)) = N3.frac (-392058888785) 1099511627776 := root129_rup_cert (-392058888785 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G016082P06AtanValue.lo = N3.frac (-392058888787) (1099511627776) := by simp only [q11EdgeS005G016082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G016082P06AtanValue.hi = N3.frac (-392058888785) (1099511627776) := by simp only [q11EdgeS005G016082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-392058888787 : Int) * 1099511627776 = (-392058888787 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G016082P06AtanPositive.hi)) = q11EdgeS005G016082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-392058888785 : Int) * 1099511627776 = (-392058888785 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G016082P06AtanPositive.lo)) = q11EdgeS005G016082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G016082P06 : EV := ⟨⟨((-29123674763 : Rat) / 1099511627776), ((-3640459345 : Rat) / 137438953472)⟩, ⟨((243381572211 : Rat) / 2199023255552), ((243381572215 : Rat) / 2199023255552)⟩, ⟨((-392058888787 : Rat) / 1099511627776), ((-392058888785 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G016082P06AtU_exact : edge q11EdgeS005G016082P06U q11EdgeS005G016082Y = q11EdgeS005G016082P06 := by
  refine q11Edge082_exact q11EdgeS005G016082P06U q11EdgeS005G016082Y q11EdgeS005G016082P06LogArgument q11EdgeS005G016082P06AtanArgument q11EdgeS005G016082P06LogValue q11EdgeS005G016082P06AtanValue q11EdgeS005G016082P06
    q11EdgeS005G016082P06LogArgument_exact q11EdgeS005G016082P06AtanArgument_exact q11EdgeS005G016082P06LogValue_exact q11EdgeS005G016082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P06U = N3.frac (-65559357268652705271) (168135417552297605000) := by simp only [q11EdgeS005G016082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-65559357268652705271 : Int) * 1 < (0 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G016082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082P06LogValue.lo = N3.frac (243381572211) (1099511627776) := by simp only [q11EdgeS005G016082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082P06LogValue.hi = N3.frac (243381572215) (1099511627776) := by simp only [q11EdgeS005G016082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (243381572211 : Int) * (2199023255552 : Int) = (243381572211 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.lo) = N3.frac (243381572211) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (243381572215 : Int) * (2199023255552 : Int) = (243381572215 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.hi) = N3.frac (243381572215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082P06AtanValue.lo = N3.frac (-392058888787) (1099511627776) := by simp only [q11EdgeS005G016082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082P06AtanValue.hi = N3.frac (-392058888785) (1099511627776) := by simp only [q11EdgeS005G016082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((243381572215 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1955641683337 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1955641683337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-65559357268652705271 : Int) * (-1955641683337 : Int) * (369733693279448362564672552960000 : Int) = (128210611807359763078217372769327 : Int) * 168135417552297605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.hi) - (1 : Rat))) = N3.frac (128210611807359763078217372769327) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (-392058888787 : Int) * (577708895749138066507300864 : Int) = (-215631334751897895464015625 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082P06AtanValue.lo) = N3.frac (-215631334751897895464015625) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((128210611807359763078217372769327 : Int) * 577708895749138066507300864 + (-215631334751897895464015625 : Int) * 369733693279448362564672552960000) * (369733693279448362564672552960000 : Int) = (-9793442433854890018752627230673 : Int) * 369733693279448362564672552960000 * 577708895749138066507300864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P06AtanValue.lo)) = N3.frac (-9793442433854890018752627230673) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((243381572211 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1955641683341 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1955641683341) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-65559357268652705271 : Int) * (-1955641683341 : Int) * (369733693279448362564672552960000 : Int) = (128210611807622000507291983590411 : Int) * 168135417552297605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.lo) - (1 : Rat))) = N3.frac (128210611807622000507291983590411) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (-392058888785 : Int) * (577708895749138066507300864 : Int) = (-215631334750797900841171875 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082P06AtanValue.hi) = N3.frac (-215631334750797900841171875) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((128210611807622000507291983590411 : Int) * 577708895749138066507300864 + (-215631334750797900841171875 : Int) * 369733693279448362564672552960000) * (369733693279448362564672552960000 : Int) = (-9793442432888656031058016409589 : Int) * 369733693279448362564672552960000 * 577708895749138066507300864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P06AtanValue.hi)) = N3.frac (-9793442432888656031058016409589) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (369733693279448362564672552960000 : Nat) := by decide +kernel
  have hInt79 : (-29123674763 : Int) * 369733693279448362564672552960000 ≤ (-9793442433854890018752627230673 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-9793442433854890018752627230673 : Int) * 1099511627776 < ((-29123674763 : Int)+1) * 369733693279448362564672552960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P06AtanValue.lo))) = N3.frac (-29123674763) 1099511627776 := root129_rdn_cert (-29123674763 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (369733693279448362564672552960000 : Nat) := by decide +kernel
  have hInt83 : ((-29123674760 : Int)-1) * 369733693279448362564672552960000 < (-9793442432888656031058016409589 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-9793442432888656031058016409589 : Int) * 1099511627776 ≤ (-29123674760 : Int) * 369733693279448362564672552960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P06AtanValue.hi))) = N3.frac (-29123674760) 1099511627776 := root129_rup_cert (-29123674760 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082P06.g.lo = N3.frac (-29123674763) (1099511627776) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-29123674763 : Int) * 1099511627776 = (-29123674763 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P06AtanValue.lo))) = q11EdgeS005G016082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082P06.g.hi = N3.frac (-3640459345) (137438953472) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-29123674760 : Int) * 137438953472 = (-3640459345 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P06AtanValue.hi))) = q11EdgeS005G016082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082P06.l.lo = N3.frac (243381572211) (2199023255552) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (243381572211 : Int) * 2199023255552 = (243381572211 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.lo) = q11EdgeS005G016082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082P06.l.hi = N3.frac (243381572215) (2199023255552) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (243381572215 : Int) * 2199023255552 = (243381572215 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P06LogValue.hi) = q11EdgeS005G016082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082P06.a.lo = N3.frac (-392058888787) (1099511627776) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-392058888787 : Int) * 1099511627776 = (-392058888787 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082P06AtanValue.lo = q11EdgeS005G016082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082P06.a.hi = N3.frac (-392058888785) (1099511627776) := by simp only [q11EdgeS005G016082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-392058888785 : Int) * 1099511627776 = (-392058888785 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082P06AtanValue.hi = q11EdgeS005G016082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082P06_exact : edge (q11EdgeS005G016082X - pinnedEdge 6) q11EdgeS005G016082Y = q11EdgeS005G016082P06 := by
  rw [q11EdgeS005G016082P06U_exact]
  exact q11EdgeS005G016082P06AtU_exact

end Li2Lean.P0.Q11Data
end
