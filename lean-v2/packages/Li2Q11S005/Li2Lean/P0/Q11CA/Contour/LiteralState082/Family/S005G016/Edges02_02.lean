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

def q11EdgeS005G016082P02U : Rat := ((18508351507496097229 : Rat) / 168135417552297605000)
def q11EdgeS005G016082P02LogArgument : Rat := ((31318256234825226573866207460666621478441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082P02AtanArgument : Rat := ((18508351507496097229 : Rat) / 175999139655000000000)
theorem q11EdgeS005G016082P02U_exact : q11EdgeS005G016082X - pinnedEdge 2 = q11EdgeS005G016082P02U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 32 - (16 : Int) * 168135417552297605000) * (168135417552297605000 : Int) = (18508351507496097229 : Int) * 168135417552297605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X - pinnedEdge 2) = N3.frac (18508351507496097229) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082P02U = N3.frac (18508351507496097229) (168135417552297605000) := by simp only [q11EdgeS005G016082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (18508351507496097229 : Int) * 168135417552297605000 = (18508351507496097229 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X - pinnedEdge 2) = q11EdgeS005G016082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082P02LogArgument_exact : q11EdgeS005G016082P02U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082P02LogArgument := by
  have hBridge1 : q11EdgeS005G016082P02U = N3.frac (18508351507496097229) (168135417552297605000) := by simp only [q11EdgeS005G016082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18508351507496097229 : Int) * (18508351507496097229 : Int) * (28269518635485465554585214488736025000000 : Int) = (342559075525033054841207460666621478441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P02U * q11EdgeS005G016082P02U) = N3.frac (342559075525033054841207460666621478441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02U ^ 2) = (q11EdgeS005G016082P02U * q11EdgeS005G016082P02U) := pow_two q11EdgeS005G016082P02U
  have hBridge8 : (q11EdgeS005G016082P02U ^ 2) = N3.frac (342559075525033054841207460666621478441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((342559075525033054841207460666621478441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (31318256234825226573866207460666621478441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082P02U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (31318256234825226573866207460666621478441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082P02LogArgument = N3.frac (31318256234825226573866207460666621478441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31318256234825226573866207460666621478441 : Int) * 28269518635485465554585214488736025000000 = (31318256234825226573866207460666621478441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082P02U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082P02AtanArgument_exact : q11EdgeS005G016082P02U / q11EdgeS005G016082Y = q11EdgeS005G016082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G016082P02U = N3.frac (18508351507496097229) (168135417552297605000) := by simp only [q11EdgeS005G016082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (18508351507496097229 : Int) * 33627083510459521 * (175999139655000000000 : Int) = (18508351507496097229 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P02U / q11EdgeS005G016082Y) = N3.frac (18508351507496097229) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082P02AtanArgument = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18508351507496097229 : Int) * 175999139655000000000 = (18508351507496097229 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P02U / q11EdgeS005G016082Y) = q11EdgeS005G016082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082P02LogK : Int := 0
def q11EdgeS005G016082P02LogDown : Rat := ((1218088901189 : Rat) / 1099511627776)
def q11EdgeS005G016082P02LogUp : Rat := ((609044450595 : Rat) / 549755813888)
def q11EdgeS005G016082P02LogY : Rat := ((118577273413 : Rat) / 2317600528965)
theorem q11EdgeS005G016082P02LogK_exact : logRed q11EdgeS005G016082P02LogArgument = q11EdgeS005G016082P02LogK := by
  have hBridge1 : q11EdgeS005G016082P02LogArgument = N3.frac (31318256234825226573866207460666621478441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (962745988327521193731841105923033331161 : Int) * 31318256234825226573866207460666621478441 + (-1066573716385941590054916621682126363319 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082P02LogArgument.num = (31318256234825226573866207460666621478441 : Int) ∧ q11EdgeS005G016082P02LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (962745988327521193731841105923033331161) (-1066573716385941590054916621682126363319) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 31318256234825226573866207460666621478441 := by decide +kernel
  have hInt6 : (31318256234825226573866207460666621478441 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 31318256234825226573866207460666621478441 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (31318256234825226573866207460666621478441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (31318256234825226573866207460666621478441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P02LogArgument / pow2z (0 : Int)) = N3.frac (31318256234825226573866207460666621478441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (31318256234825226573866207460666621478441 : Int) * 3 ≤ (4 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G016082P02LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 28269518635485465554585214488736025000000 ≤ (31318256234825226573866207460666621478441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G016082P02LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31318256234825226573866207460666621478441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G016082P02LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G016082P02LogDown_exact : rdn (q11EdgeS005G016082P02LogArgument / pow2z q11EdgeS005G016082P02LogK) = q11EdgeS005G016082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P02LogArgument = N3.frac (31318256234825226573866207460666621478441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31318256234825226573866207460666621478441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (31318256234825226573866207460666621478441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P02LogArgument / pow2z q11EdgeS005G016082P02LogK) = N3.frac (31318256234825226573866207460666621478441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28269518635485465554585214488736025000000 : Nat) := by decide +kernel
  have hInt17 : (1218088901189 : Int) * 28269518635485465554585214488736025000000 ≤ (31318256234825226573866207460666621478441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (31318256234825226573866207460666621478441 : Int) * 1099511627776 < ((1218088901189 : Int)+1) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082P02LogArgument / pow2z q11EdgeS005G016082P02LogK)) = N3.frac (1218088901189) 1099511627776 := root129_rdn_cert (1218088901189 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P02LogDown = N3.frac (1218088901189) (1099511627776) := by simp only [q11EdgeS005G016082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1218088901189 : Int) * 1099511627776 = (1218088901189 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082P02LogArgument / pow2z q11EdgeS005G016082P02LogK)) = q11EdgeS005G016082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P02LogUp_exact : rup (q11EdgeS005G016082P02LogArgument / pow2z q11EdgeS005G016082P02LogK) = q11EdgeS005G016082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P02LogArgument = N3.frac (31318256234825226573866207460666621478441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31318256234825226573866207460666621478441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (31318256234825226573866207460666621478441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P02LogArgument / pow2z q11EdgeS005G016082P02LogK) = N3.frac (31318256234825226573866207460666621478441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28269518635485465554585214488736025000000 : Nat) := by decide +kernel
  have hInt17 : ((1218088901190 : Int)-1) * 28269518635485465554585214488736025000000 < (31318256234825226573866207460666621478441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (31318256234825226573866207460666621478441 : Int) * 1099511627776 ≤ (1218088901190 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082P02LogArgument / pow2z q11EdgeS005G016082P02LogK)) = N3.frac (1218088901190) 1099511627776 := root129_rup_cert (1218088901190 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P02LogUp = N3.frac (609044450595) (549755813888) := by simp only [q11EdgeS005G016082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1218088901190 : Int) * 549755813888 = (609044450595 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082P02LogArgument / pow2z q11EdgeS005G016082P02LogK)) = q11EdgeS005G016082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P02LogY_exact : logCoordinate q11EdgeS005G016082P02LogDown = q11EdgeS005G016082P02LogY := by
  have hBridge1 : q11EdgeS005G016082P02LogDown = N3.frac (1218088901189) (1099511627776) := by simp only [q11EdgeS005G016082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1218088901189 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (118577273413 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082P02LogDown - (1 : Rat)) = N3.frac (118577273413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1218088901189 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2317600528965 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P02LogDown + (1 : Rat)) = N3.frac (2317600528965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (118577273413 : Int) * 1099511627776 * (2317600528965 : Int) = (118577273413 : Int) * 1099511627776 * (2317600528965 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082P02LogDown - (1 : Rat)) / (q11EdgeS005G016082P02LogDown + (1 : Rat))) = N3.frac (118577273413) (2317600528965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082P02LogDown = ((q11EdgeS005G016082P02LogDown - (1 : Rat)) / (q11EdgeS005G016082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082P02LogDown = N3.frac (118577273413) (2317600528965) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (118577273413 : Int) * 2317600528965 = (118577273413 : Int) * 2317600528965 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082P02LogDown = q11EdgeS005G016082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082P02LogH0 : Rat := ((344552912173691776723394088905588090359802004541583161700300589503635230660529355518251680179064754713720229723460975957287868 : Rat) / 344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125)
def q11EdgeS005G016082P02LogH1 : Rat := ((21397398884388474534623177908435060341631945373299795613106411931948411358881820466427553768017448047 : Rat) / 64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125)
def q11EdgeS005G016082P02LogH2 : Rat := ((2390920594649552668638673189352324673698985552536004383494082861227829483488 : Rat) / 11932246404149000244081106649068565406070859386198910334327182389122215203125)
def q11EdgeS005G016082P02LogH3 : Rat := ((318003743295895481493759688790727802671883475603527 : Rat) / 2221493518389302018987945213443522220815808356048125)
def q11EdgeS005G016082P02LogH4 : Rat := ((6578948828708653117077844 : Rat) / 59083994330447325843683475)
def q11EdgeS005G016082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P02LogP1 : Rat := ((14060569770061356668569 : Rat) / 5371272211858847803971225)
def q11EdgeS005G016082P02LogP2 : Rat := ((197699622258763272338542145759037886112507761 : Rat) / 28850565173887039207635652122643145724880628000625)
def q11EdgeS005G016082P02LogP3 : Rat := ((2779769332284116174828730333787167621760204819721504476537117264009 : Rat) / 154964239014922081091962424013877472806115056963622212134119251806782015625)
def q11EdgeS005G016082P02LogP4 : Rat := ((39085140641257686324584107606611917143873586063538074501234674030318992148724488285233121 : Rat) / 832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625)
def q11EdgeS005G016082P02LogP5 : Rat := ((549559346959064373135888111223095845162077204139679090285002088359191970338991917900683360119163341742098473849 : Rat) / 4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625)
def q11EdgeS005G016082P02LogP6 : Rat := ((7727117540707281083108831869518693600338286387922221187464389492694759820662094207857405921317733567776573715269229363864513806752081 : Rat) / 24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625)
theorem q11EdgeS005G016082P02LogH6_exact : hsum (q11EdgeS005G016082P02LogY ^ 2) 6 0 = q11EdgeS005G016082P02LogH6 := by
  have hBridge1 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge8 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082P02LogH5_exact : hsum (q11EdgeS005G016082P02LogY ^ 2) 5 1 = q11EdgeS005G016082P02LogH5 := by
  have hBridge1 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge8 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14060569770061356668569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5371272211858847803971225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH6)) = q11EdgeS005G016082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 5 0 q11EdgeS005G016082P02LogH6 q11EdgeS005G016082P02LogH5 q11EdgeS005G016082P02LogH6_exact hBridge32
theorem q11EdgeS005G016082P02LogH4_exact : hsum (q11EdgeS005G016082P02LogY ^ 2) 4 2 = q11EdgeS005G016082P02LogH4 := by
  have hBridge1 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge8 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P02LogH4 = N3.frac (6578948828708653117077844) (59083994330447325843683475) := by simp only [q11EdgeS005G016082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59083994330447325843683475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14060569770061356668569 : Int) * (1 : Int) * (59083994330447325843683475 : Int) = (14060569770061356668569 : Int) * 5371272211858847803971225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH5) = N3.frac (14060569770061356668569) (59083994330447325843683475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59083994330447325843683475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (59083994330447325843683475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59083994330447325843683475 + (14060569770061356668569 : Int) * 9) * (59083994330447325843683475 : Int) = (6578948828708653117077844 : Int) * 9 * 59083994330447325843683475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH5)) = N3.frac (6578948828708653117077844) (59083994330447325843683475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59083994330447325843683475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59083994330447325843683475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6578948828708653117077844 : Int) * 59083994330447325843683475 = (6578948828708653117077844 : Int) * 59083994330447325843683475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH5)) = q11EdgeS005G016082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 4 1 q11EdgeS005G016082P02LogH5 q11EdgeS005G016082P02LogH4 q11EdgeS005G016082P02LogH5_exact hBridge32
theorem q11EdgeS005G016082P02LogH3_exact : hsum (q11EdgeS005G016082P02LogY ^ 2) 3 3 = q11EdgeS005G016082P02LogH3 := by
  have hBridge1 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge8 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P02LogH3 = N3.frac (318003743295895481493759688790727802671883475603527) (2221493518389302018987945213443522220815808356048125) := by simp only [q11EdgeS005G016082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P02LogH4 = N3.frac (6578948828708653117077844) (59083994330447325843683475) := by simp only [q11EdgeS005G016082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59083994330447325843683475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (317356216912757431283992173349074602973686908006875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14060569770061356668569 : Int) * (6578948828708653117077844 : Int) * (317356216912757431283992173349074602973686908006875 : Int) = (92503769019721458538216491664742814028081085236 : Int) * 5371272211858847803971225 * 59083994330447325843683475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH4) = N3.frac (92503769019721458538216491664742814028081085236) (317356216912757431283992173349074602973686908006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (317356216912757431283992173349074602973686908006875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2221493518389302018987945213443522220815808356048125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 317356216912757431283992173349074602973686908006875 + (92503769019721458538216491664742814028081085236 : Int) * 7) * (2221493518389302018987945213443522220815808356048125 : Int) = (318003743295895481493759688790727802671883475603527 : Int) * 7 * 317356216912757431283992173349074602973686908006875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH4)) = N3.frac (318003743295895481493759688790727802671883475603527) (2221493518389302018987945213443522220815808356048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2221493518389302018987945213443522220815808356048125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2221493518389302018987945213443522220815808356048125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (318003743295895481493759688790727802671883475603527 : Int) * 2221493518389302018987945213443522220815808356048125 = (318003743295895481493759688790727802671883475603527 : Int) * 2221493518389302018987945213443522220815808356048125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH4)) = q11EdgeS005G016082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 3 2 q11EdgeS005G016082P02LogH4 q11EdgeS005G016082P02LogH3 q11EdgeS005G016082P02LogH4_exact hBridge32
theorem q11EdgeS005G016082P02LogH2_exact : hsum (q11EdgeS005G016082P02LogY ^ 2) 2 4 = q11EdgeS005G016082P02LogH2 := by
  have hBridge1 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge8 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P02LogH2 = N3.frac (2390920594649552668638673189352324673698985552536004383494082861227829483488) (11932246404149000244081106649068565406070859386198910334327182389122215203125) := by simp only [q11EdgeS005G016082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P02LogH3 = N3.frac (318003743295895481493759688790727802671883475603527) (2221493518389302018987945213443522220815808356048125) := by simp only [q11EdgeS005G016082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2221493518389302018987945213443522220815808356048125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11932246404149000244081106649068565406070859386198910334327182389122215203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14060569770061356668569 : Int) * (318003743295895481493759688790727802671883475603527 : Int) * (11932246404149000244081106649068565406070859386198910334327182389122215203125 : Int) = (4471313819752619822451859538611592484813675296222316628646383403386442863 : Int) * 5371272211858847803971225 * 2221493518389302018987945213443522220815808356048125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH3) = N3.frac (4471313819752619822451859538611592484813675296222316628646383403386442863) (11932246404149000244081106649068565406070859386198910334327182389122215203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11932246404149000244081106649068565406070859386198910334327182389122215203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11932246404149000244081106649068565406070859386198910334327182389122215203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11932246404149000244081106649068565406070859386198910334327182389122215203125 + (4471313819752619822451859538611592484813675296222316628646383403386442863 : Int) * 5) * (11932246404149000244081106649068565406070859386198910334327182389122215203125 : Int) = (2390920594649552668638673189352324673698985552536004383494082861227829483488 : Int) * 5 * 11932246404149000244081106649068565406070859386198910334327182389122215203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH3)) = N3.frac (2390920594649552668638673189352324673698985552536004383494082861227829483488) (11932246404149000244081106649068565406070859386198910334327182389122215203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11932246404149000244081106649068565406070859386198910334327182389122215203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11932246404149000244081106649068565406070859386198910334327182389122215203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2390920594649552668638673189352324673698985552536004383494082861227829483488 : Int) * 11932246404149000244081106649068565406070859386198910334327182389122215203125 = (2390920594649552668638673189352324673698985552536004383494082861227829483488 : Int) * 11932246404149000244081106649068565406070859386198910334327182389122215203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH3)) = q11EdgeS005G016082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 2 3 q11EdgeS005G016082P02LogH3 q11EdgeS005G016082P02LogH2 q11EdgeS005G016082P02LogH3_exact hBridge32
theorem q11EdgeS005G016082P02LogH1_exact : hsum (q11EdgeS005G016082P02LogY ^ 2) 1 5 = q11EdgeS005G016082P02LogH1 := by
  have hBridge1 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge8 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P02LogH1 = N3.frac (21397398884388474534623177908435060341631945373299795613106411931948411358881820466427553768017448047) (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125) := by simp only [q11EdgeS005G016082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P02LogH2 = N3.frac (2390920594649552668638673189352324673698985552536004383494082861227829483488) (11932246404149000244081106649068565406070859386198910334327182389122215203125) := by simp only [q11EdgeS005G016082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11932246404149000244081106649068565406070859386198910334327182389122215203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14060569770061356668569 : Int) * (2390920594649552668638673189352324673698985552536004383494082861227829483488 : Int) * (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 : Int) = (33617705835746622919184464296910554737532067104428319798962859410852701934535066111777619674088672 : Int) * 5371272211858847803971225 * 11932246404149000244081106649068565406070859386198910334327182389122215203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH2) = N3.frac (33617705835746622919184464296910554737532067104428319798962859410852701934535066111777619674088672) (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 + (33617705835746622919184464296910554737532067104428319798962859410852701934535066111777619674088672 : Int) * 3) * (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 : Int) = (21397398884388474534623177908435060341631945373299795613106411931948411358881820466427553768017448047 : Int) * 3 * 64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH2)) = N3.frac (21397398884388474534623177908435060341631945373299795613106411931948411358881820466427553768017448047) (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21397398884388474534623177908435060341631945373299795613106411931948411358881820466427553768017448047 : Int) * 64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 = (21397398884388474534623177908435060341631945373299795613106411931948411358881820466427553768017448047 : Int) * 64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH2)) = q11EdgeS005G016082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 1 4 q11EdgeS005G016082P02LogH2 q11EdgeS005G016082P02LogH1 q11EdgeS005G016082P02LogH2_exact hBridge32
theorem q11EdgeS005G016082P02LogH0_exact : hsum (q11EdgeS005G016082P02LogY ^ 2) 0 6 = q11EdgeS005G016082P02LogH0 := by
  have hBridge1 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge8 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P02LogH0 = N3.frac (344552912173691776723394088905588090359802004541583161700300589503635230660529355518251680179064754713720229723460975957287868) (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125) := by simp only [q11EdgeS005G016082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P02LogH1 = N3.frac (21397398884388474534623177908435060341631945373299795613106411931948411358881820466427553768017448047) (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125) := by simp only [q11EdgeS005G016082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14060569770061356668569 : Int) * (21397398884388474534623177908435060341631945373299795613106411931948411358881820466427553768017448047 : Int) * (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 : Int) = (300859619911777183089525587620938208289909376208951498529674899944829940221655691510971549178433679250187412862028955334743 : Int) * 5371272211858847803971225 * 64091343535658183735111980332414449360683239918586101879922347217612675970841856200947328445030078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH1) = N3.frac (300859619911777183089525587620938208289909376208951498529674899944829940221655691510971549178433679250187412862028955334743) (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 + (300859619911777183089525587620938208289909376208951498529674899944829940221655691510971549178433679250187412862028955334743 : Int) * 1) * (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 : Int) = (344552912173691776723394088905588090359802004541583161700300589503635230660529355518251680179064754713720229723460975957287868 : Int) * 1 * 344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH1)) = N3.frac (344552912173691776723394088905588090359802004541583161700300589503635230660529355518251680179064754713720229723460975957287868) (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (344552912173691776723394088905588090359802004541583161700300589503635230660529355518251680179064754713720229723460975957287868 : Int) * 344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 = (344552912173691776723394088905588090359802004541583161700300589503635230660529355518251680179064754713720229723460975957287868 : Int) * 344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P02LogY ^ 2) * q11EdgeS005G016082P02LogH1)) = q11EdgeS005G016082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 0 5 q11EdgeS005G016082P02LogH1 q11EdgeS005G016082P02LogH0 q11EdgeS005G016082P02LogH1_exact hBridge32
theorem q11EdgeS005G016082P02LogP0_exact : (q11EdgeS005G016082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P02LogP0 := by
  have hBridge1 : q11EdgeS005G016082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082P02LogP1_exact : (q11EdgeS005G016082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P02LogP1 := by
  have hBridge1 : q11EdgeS005G016082P02LogP1 = N3.frac (14060569770061356668569) (5371272211858847803971225) := by simp only [q11EdgeS005G016082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge10 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (14060569770061356668569 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 1 * 5371272211858847803971225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P02LogP0 * (q11EdgeS005G016082P02LogY ^ 2)) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14060569770061356668569 : Int) * 5371272211858847803971225 = (14060569770061356668569 : Int) * 5371272211858847803971225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P02LogP0 * (q11EdgeS005G016082P02LogY ^ 2)) = q11EdgeS005G016082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 0 q11EdgeS005G016082P02LogP0 q11EdgeS005G016082P02LogP1 q11EdgeS005G016082P02LogP0_exact hBridge19
theorem q11EdgeS005G016082P02LogP2_exact : (q11EdgeS005G016082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P02LogP2 := by
  have hBridge1 : q11EdgeS005G016082P02LogP2 = N3.frac (197699622258763272338542145759037886112507761) (28850565173887039207635652122643145724880628000625) := by simp only [q11EdgeS005G016082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P02LogP1 = N3.frac (14060569770061356668569) (5371272211858847803971225) := by simp only [q11EdgeS005G016082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge10 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge9.trans hBridge8
  have hInt11 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (28850565173887039207635652122643145724880628000625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14060569770061356668569 : Int) * (14060569770061356668569 : Int) * (28850565173887039207635652122643145724880628000625 : Int) = (197699622258763272338542145759037886112507761 : Int) * 5371272211858847803971225 * 5371272211858847803971225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P02LogP1 * (q11EdgeS005G016082P02LogY ^ 2)) = N3.frac (197699622258763272338542145759037886112507761) (28850565173887039207635652122643145724880628000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28850565173887039207635652122643145724880628000625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (28850565173887039207635652122643145724880628000625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (197699622258763272338542145759037886112507761 : Int) * 28850565173887039207635652122643145724880628000625 = (197699622258763272338542145759037886112507761 : Int) * 28850565173887039207635652122643145724880628000625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P02LogP1 * (q11EdgeS005G016082P02LogY ^ 2)) = q11EdgeS005G016082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 1 q11EdgeS005G016082P02LogP1 q11EdgeS005G016082P02LogP2 q11EdgeS005G016082P02LogP1_exact hBridge19
theorem q11EdgeS005G016082P02LogP3_exact : (q11EdgeS005G016082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P02LogP3 := by
  have hBridge1 : q11EdgeS005G016082P02LogP3 = N3.frac (2779769332284116174828730333787167621760204819721504476537117264009) (154964239014922081091962424013877472806115056963622212134119251806782015625) := by simp only [q11EdgeS005G016082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P02LogP2 = N3.frac (197699622258763272338542145759037886112507761) (28850565173887039207635652122643145724880628000625) := by simp only [q11EdgeS005G016082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge10 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge9.trans hBridge8
  have hInt11 : (28850565173887039207635652122643145724880628000625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (154964239014922081091962424013877472806115056963622212134119251806782015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (197699622258763272338542145759037886112507761 : Int) * (14060569770061356668569 : Int) * (154964239014922081091962424013877472806115056963622212134119251806782015625 : Int) = (2779769332284116174828730333787167621760204819721504476537117264009 : Int) * 28850565173887039207635652122643145724880628000625 * 5371272211858847803971225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P02LogP2 * (q11EdgeS005G016082P02LogY ^ 2)) = N3.frac (2779769332284116174828730333787167621760204819721504476537117264009) (154964239014922081091962424013877472806115056963622212134119251806782015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154964239014922081091962424013877472806115056963622212134119251806782015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (154964239014922081091962424013877472806115056963622212134119251806782015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2779769332284116174828730333787167621760204819721504476537117264009 : Int) * 154964239014922081091962424013877472806115056963622212134119251806782015625 = (2779769332284116174828730333787167621760204819721504476537117264009 : Int) * 154964239014922081091962424013877472806115056963622212134119251806782015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P02LogP2 * (q11EdgeS005G016082P02LogY ^ 2)) = q11EdgeS005G016082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 2 q11EdgeS005G016082P02LogP2 q11EdgeS005G016082P02LogP3 q11EdgeS005G016082P02LogP2_exact hBridge19
theorem q11EdgeS005G016082P02LogP4_exact : (q11EdgeS005G016082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P02LogP4 := by
  have hBridge1 : q11EdgeS005G016082P02LogP4 = N3.frac (39085140641257686324584107606611917143873586063538074501234674030318992148724488285233121) (832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625) := by simp only [q11EdgeS005G016082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P02LogP3 = N3.frac (2779769332284116174828730333787167621760204819721504476537117264009) (154964239014922081091962424013877472806115056963622212134119251806782015625) := by simp only [q11EdgeS005G016082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge10 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge9.trans hBridge8
  have hInt11 : (154964239014922081091962424013877472806115056963622212134119251806782015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2779769332284116174828730333787167621760204819721504476537117264009 : Int) * (14060569770061356668569 : Int) * (832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625 : Int) = (39085140641257686324584107606611917143873586063538074501234674030318992148724488285233121 : Int) * 154964239014922081091962424013877472806115056963622212134119251806782015625 * 5371272211858847803971225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P02LogP3 * (q11EdgeS005G016082P02LogY ^ 2)) = N3.frac (39085140641257686324584107606611917143873586063538074501234674030318992148724488285233121) (832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39085140641257686324584107606611917143873586063538074501234674030318992148724488285233121 : Int) * 832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625 = (39085140641257686324584107606611917143873586063538074501234674030318992148724488285233121 : Int) * 832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P02LogP3 * (q11EdgeS005G016082P02LogY ^ 2)) = q11EdgeS005G016082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 3 q11EdgeS005G016082P02LogP3 q11EdgeS005G016082P02LogP4 q11EdgeS005G016082P02LogP3_exact hBridge19
theorem q11EdgeS005G016082P02LogP5_exact : (q11EdgeS005G016082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P02LogP5 := by
  have hBridge1 : q11EdgeS005G016082P02LogP5 = N3.frac (549559346959064373135888111223095845162077204139679090285002088359191970338991917900683360119163341742098473849) (4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625) := by simp only [q11EdgeS005G016082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P02LogP4 = N3.frac (39085140641257686324584107606611917143873586063538074501234674030318992148724488285233121) (832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625) := by simp only [q11EdgeS005G016082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge10 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge9.trans hBridge8
  have hInt11 : (832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39085140641257686324584107606611917143873586063538074501234674030318992148724488285233121 : Int) * (14060569770061356668569 : Int) * (4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625 : Int) = (549559346959064373135888111223095845162077204139679090285002088359191970338991917900683360119163341742098473849 : Int) * 832355110852703684871584160161226615073808310630988336102887626202762025595348781830484785000390625 * 5371272211858847803971225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P02LogP4 * (q11EdgeS005G016082P02LogY ^ 2)) = N3.frac (549559346959064373135888111223095845162077204139679090285002088359191970338991917900683360119163341742098473849) (4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549559346959064373135888111223095845162077204139679090285002088359191970338991917900683360119163341742098473849 : Int) * 4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625 = (549559346959064373135888111223095845162077204139679090285002088359191970338991917900683360119163341742098473849 : Int) * 4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P02LogP4 * (q11EdgeS005G016082P02LogY ^ 2)) = q11EdgeS005G016082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 4 q11EdgeS005G016082P02LogP4 q11EdgeS005G016082P02LogP5 q11EdgeS005G016082P02LogP4_exact hBridge19
theorem q11EdgeS005G016082P02LogP6_exact : (q11EdgeS005G016082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P02LogP6 := by
  have hBridge1 : q11EdgeS005G016082P02LogP6 = N3.frac (7727117540707281083108831869518693600338286387922221187464389492694759820662094207857405921317733567776573715269229363864513806752081) (24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625) := by simp only [q11EdgeS005G016082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P02LogP5 = N3.frac (549559346959064373135888111223095845162077204139679090285002088359191970338991917900683360119163341742098473849) (4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625) := by simp only [q11EdgeS005G016082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge10 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge9.trans hBridge8
  have hInt11 : (4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549559346959064373135888111223095845162077204139679090285002088359191970338991917900683360119163341742098473849 : Int) * (14060569770061356668569 : Int) * (24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625 : Int) = (7727117540707281083108831869518693600338286387922221187464389492694759820662094207857405921317733567776573715269229363864513806752081 : Int) * 4470805877321818175848111211921651326643014222926937794828193696151823385978022075671957254933588584863247302735051259765625 * 5371272211858847803971225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P02LogP5 * (q11EdgeS005G016082P02LogY ^ 2)) = N3.frac (7727117540707281083108831869518693600338286387922221187464389492694759820662094207857405921317733567776573715269229363864513806752081) (24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7727117540707281083108831869518693600338286387922221187464389492694759820662094207857405921317733567776573715269229363864513806752081 : Int) * 24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625 = (7727117540707281083108831869518693600338286387922221187464389492694759820662094207857405921317733567776573715269229363864513806752081 : Int) * 24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P02LogP5 * (q11EdgeS005G016082P02LogY ^ 2)) = q11EdgeS005G016082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02LogY ^ 2) 5 q11EdgeS005G016082P02LogP5 q11EdgeS005G016082P02LogP6 q11EdgeS005G016082P02LogP5_exact hBridge19
def q11EdgeS005G016082P02LogPositive : QI := ⟨((56304368479 : Rat) / 549755813888), ((1759511515 : Rat) / 17179869184)⟩
theorem q11EdgeS005G016082P02LogPositive_exact : logPos q11EdgeS005G016082P02LogArgument q11EdgeS005G016082P02LogK = q11EdgeS005G016082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082P02LogArgument q11EdgeS005G016082P02LogK q11EdgeS005G016082P02LogDown q11EdgeS005G016082P02LogUp q11EdgeS005G016082P02LogY q11EdgeS005G016082P02LogH0 q11EdgeS005G016082P02LogP6 q11EdgeS005G016082P02LogPositive
    q11EdgeS005G016082P02LogDown_exact q11EdgeS005G016082P02LogUp_exact q11EdgeS005G016082P02LogY_exact q11EdgeS005G016082P02LogH0_exact q11EdgeS005G016082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P02LogDown = N3.frac (1218088901189) (1099511627776) := by simp only [q11EdgeS005G016082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P02LogUp = N3.frac (609044450595) (549755813888) := by simp only [q11EdgeS005G016082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P02LogY = N3.frac (118577273413) (2317600528965) := by simp only [q11EdgeS005G016082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082P02LogH0 = N3.frac (344552912173691776723394088905588090359802004541583161700300589503635230660529355518251680179064754713720229723460975957287868) (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125) := by simp only [q11EdgeS005G016082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P02LogP6 = N3.frac (7727117540707281083108831869518693600338286387922221187464389492694759820662094207857405921317733567776573715269229363864513806752081) (24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625) := by simp only [q11EdgeS005G016082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1218088901189 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2317600528965 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2317600528965 ≤ (118577273413 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G016082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (118577273413 : Int) * (344552912173691776723394088905588090359802004541583161700300589503635230660529355518251680179064754713720229723460975957287868 : Int) * (797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625 : Int) = (40856144872065225954119650153505948934150791837072774292813532965857632703452909976600409792339594218320584222308001526723142933783853484 : Int) * 2317600528965 * 344252052553779999540304563317967152151512095165374210201770914603690400720307699826740708629886321034470042310598947001953125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogH0) = N3.frac (40856144872065225954119650153505948934150791837072774292813532965857632703452909976600409792339594218320584222308001526723142933783853484) (797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (40856144872065225954119650153505948934150791837072774292813532965857632703452909976600409792339594218320584222308001526723142933783853484 : Int) * (797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625 : Int) = (81712289744130451908239300307011897868301583674145548585627065931715265406905819953200819584679188436641168444616003053446285867567706968 : Int) * 1 * 797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogH0)) = N3.frac (81712289744130451908239300307011897868301583674145548585627065931715265406905819953200819584679188436641168444616003053446285867567706968) (797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (55654662972083853577726381364691861323732866926329015888250849672857375189222086125582935743825452364761319630550467624721488720339853705769105374371329345703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (118577273413 : Int) * (7727117540707281083108831869518693600338286387922221187464389492694759820662094207857405921317733567776573715269229363864513806752081 : Int) * (55654662972083853577726381364691861323732866926329015888250849672857375189222086125582935743825452364761319630550467624721488720339853705769105374371329345703125 : Int) = (916260529318835426391638732626966071761886334312549402724226441076390901407015991570271274849018058511730747931828623184770515951554954243722453 : Int) * 2317600528965 * 24013915373473898881647160611926798513925565674703214001063710562733740668264132523837623089427491743936895624340038701973125962687814485937744140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) = N3.frac (916260529318835426391638732626966071761886334312549402724226441076390901407015991570271274849018058511730747931828623184770515951554954243722453) (55654662972083853577726381364691861323732866926329015888250849672857375189222086125582935743825452364761319630550467624721488720339853705769105374371329345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2317600528965 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (118577273413 : Int) * (118577273413 : Int) * (5371272211858847803971225 : Int) = (14060569770061356668569 : Int) * 2317600528965 * 2317600528965 := by decide +kernel
  have hBridge36 : (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) = N3.frac (14060569770061356668569) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G016082P02LogY ^ 2) = (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogY) := pow_two q11EdgeS005G016082P02LogY
  have hBridge38 : (q11EdgeS005G016082P02LogY ^ 2) = N3.frac (14060569770061356668569) (5371272211858847803971225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5371272211858847803971225 - (14060569770061356668569 : Int) * 1) * (5371272211858847803971225 : Int) = (5357211642088786447302656 : Int) * 1 * 5371272211858847803971225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2)) = N3.frac (5357211642088786447302656) (5371272211858847803971225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (55654662972083853577726381364691861323732866926329015888250849672857375189222086125582935743825452364761319630550467624721488720339853705769105374371329345703125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5371272211858847803971225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (55508973786936891653717395779275402098926647221919806406738965664996837628317523494038774123270472222075557089953406761168948565318296521877844551270400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5357211642088786447302656 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (916260529318835426391638732626966071761886334312549402724226441076390901407015991570271274849018058511730747931828623184770515951554954243722453 : Int) * 5371272211858847803971225 * (55508973786936891653717395779275402098926647221919806406738965664996837628317523494038774123270472222075557089953406761168948565318296521877844551270400000000000 : Int) = (916260529318835426391638732626966071761886334312549402724226441076390901407015991570271274849018058511730747931828623184770515951554954243722453 : Int) * 55654662972083853577726381364691861323732866926329015888250849672857375189222086125582935743825452364761319630550467624721488720339853705769105374371329345703125 * (5357211642088786447302656 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) / ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2))) = N3.frac (916260529318835426391638732626966071761886334312549402724226441076390901407015991570271274849018058511730747931828623184770515951554954243722453) (55508973786936891653717395779275402098926647221919806406738965664996837628317523494038774123270472222075557089953406761168948565318296521877844551270400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (55508973786936891653717395779275402098926647221919806406738965664996837628317523494038774123270472222075557089953406761168948565318296521877844551270400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (27754486893468445826858697889637701049463323610959903203369482832498418814158761747019387061635236111037778544976703380584474282659148260938922275635200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (916260529318835426391638732626966071761886334312549402724226441076390901407015991570271274849018058511730747931828623184770515951554954243722453 : Int) * (27754486893468445826858697889637701049463323610959903203369482832498418814158761747019387061635236111037778544976703380584474282659148260938922275635200000000000 : Int) = (916260529318835426391638732626966071761886334312549402724226441076390901407015991570271274849018058511730747931828623184770515951554954243722453 : Int) * 1 * 55508973786936891653717395779275402098926647221919806406738965664996837628317523494038774123270472222075557089953406761168948565318296521877844551270400000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) / ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2)))) = N3.frac (916260529318835426391638732626966071761886334312549402724226441076390901407015991570271274849018058511730747931828623184770515951554954243722453) (27754486893468445826858697889637701049463323610959903203369482832498418814158761747019387061635236111037778544976703380584474282659148260938922275635200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G016082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G016082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G016082P02LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G016082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((609044450595 : Int) * 1099511627776 - (1218088901189 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G016082P02LogUp - q11EdgeS005G016082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1218088901189 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1218088901189 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1218088901189 : Int) = (1 : Int) * 1099511627776 * (1218088901189 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G016082P02LogUp - q11EdgeS005G016082P02LogDown) / q11EdgeS005G016082P02LogDown) = N3.frac (1) (1218088901189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (27754486893468445826858697889637701049463323610959903203369482832498418814158761747019387061635236111037778544976703380584474282659148260938922275635200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((81712289744130451908239300307011897868301583674145548585627065931715265406905819953200819584679188436641168444616003053446285867567706968 : Int) * 27754486893468445826858697889637701049463323610959903203369482832498418814158761747019387061635236111037778544976703380584474282659148260938922275635200000000000 - (916260529318835426391638732626966071761886334312549402724226441076390901407015991570271274849018058511730747931828623184770515951554954243722453 : Int) * 797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625) * (712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000 : Int) = (72958338319831276822127629486706522122163511924261163409171956745890745823327848064069150257796857699712858041258731897750141672836027897537692207616246847141541 : Int) * 797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625 * 27754486893468445826858697889637701049463323610959903203369482832498418814158761747019387061635236111037778544976703380584474282659148260938922275635200000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) / ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2))))) = N3.frac (72958338319831276822127629486706522122163511924261163409171956745890745823327848064069150257796857699712858041258731897750141672836027897537692207616246847141541) (712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G016082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((72958338319831276822127629486706522122163511924261163409171956745890745823327848064069150257796857699712858041258731897750141672836027897537692207616246847141541 : Int) * 1 + (0 : Int) * 712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000) * (712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000 : Int) = (72958338319831276822127629486706522122163511924261163409171956745890745823327848064069150257796857699712858041258731897750141672836027897537692207616246847141541 : Int) * 712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) / ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2))))) + ((q11EdgeS005G016082P02LogK : Rat) * L2.lo)) = N3.frac (72958338319831276822127629486706522122163511924261163409171956745890745823327848064069150257796857699712858041258731897750141672836027897537692207616246847141541) (712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (27754486893468445826858697889637701049463323610959903203369482832498418814158761747019387061635236111037778544976703380584474282659148260938922275635200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((81712289744130451908239300307011897868301583674145548585627065931715265406905819953200819584679188436641168444616003053446285867567706968 : Int) * 27754486893468445826858697889637701049463323610959903203369482832498418814158761747019387061635236111037778544976703380584474282659148260938922275635200000000000 + (916260529318835426391638732626966071761886334312549402724226441076390901407015991570271274849018058511730747931828623184770515951554954243722453 : Int) * 797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625) * (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 : Int) = (43775002991898794314100880712155046135771072065111708311602270874056051400171093991281253490770654984182980174511441299957121304023210829454506632462338814936477 : Int) * 797838739095927506044847312782924007314839069579866688715793371065264716050477942136016705172523478037305576057490050397698563388134765625 * 27754486893468445826858697889637701049463323610959903203369482832498418814158761747019387061635236111037778544976703380584474282659148260938922275635200000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) / ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2))))) = N3.frac (43775002991898794314100880712155046135771072065111708311602270874056051400171093991281253490770654984182980174511441299957121304023210829454506632462338814936477) (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1218088901189 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((43775002991898794314100880712155046135771072065111708311602270874056051400171093991281253490770654984182980174511441299957121304023210829454506632462338814936477 : Int) * 1218088901189 + (1 : Int) * 427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000) * (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 : Int) = (43775002992249687502391326561268590995185204940239567366127567092994843824354789826112053265146956770543368001809991235790758207171089958892532541997058814936477 : Int) * 427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 * 1218088901189 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) / ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2))))) + ((q11EdgeS005G016082P02LogUp - q11EdgeS005G016082P02LogDown) / q11EdgeS005G016082P02LogDown)) = N3.frac (43775002992249687502391326561268590995185204940239567366127567092994843824354789826112053265146956770543368001809991235790758207171089958892532541997058814936477) (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G016082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((43775002992249687502391326561268590995185204940239567366127567092994843824354789826112053265146956770543368001809991235790758207171089958892532541997058814936477 : Int) * 1 + (0 : Int) * 427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000) * (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 : Int) = (43775002992249687502391326561268590995185204940239567366127567092994843824354789826112053265146956770543368001809991235790758207171089958892532541997058814936477 : Int) * 427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) / ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2))))) + ((q11EdgeS005G016082P02LogUp - q11EdgeS005G016082P02LogDown) / q11EdgeS005G016082P02LogDown)) + ((q11EdgeS005G016082P02LogK : Rat) * L2.hi)) = N3.frac (43775002992249687502391326561268590995185204940239567366127567092994843824354789826112053265146956770543368001809991235790758207171089958892532541997058814936477) (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000 : Nat) := by decide +kernel
  have hInt113 : (112608736958 : Int) * 712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000 ≤ (72958338319831276822127629486706522122163511924261163409171956745890745823327848064069150257796857699712858041258731897750141672836027897537692207616246847141541 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (72958338319831276822127629486706522122163511924261163409171956745890745823327848064069150257796857699712858041258731897750141672836027897537692207616246847141541 : Int) * 1099511627776 < ((112608736958 : Int)+1) * 712365163599023442889373245834034326936225306014637515553150059367459416230074884840164267915304393516636315987735386768334839921584805364099005074636800000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) / ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2))))) + ((q11EdgeS005G016082P02LogK : Rat) * L2.lo))) = N3.frac (112608736958) 1099511627776 := root129_rdn_cert (112608736958 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 : Nat) := by decide +kernel
  have hInt117 : ((112608736960 : Int)-1) * 427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 < (43775002992249687502391326561268590995185204940239567366127567092994843824354789826112053265146956770543368001809991235790758207171089958892532541997058814936477 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (43775002992249687502391326561268590995185204940239567366127567092994843824354789826112053265146956770543368001809991235790758207171089958892532541997058814936477 : Int) * 1099511627776 ≤ (112608736960 : Int) * 427419098159414065733623947500420596161735183608782509331890035620475649738044930904098560749182636109981789592641232061000903952950883218459403044782080000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) / ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2))))) + ((q11EdgeS005G016082P02LogUp - q11EdgeS005G016082P02LogDown) / q11EdgeS005G016082P02LogDown)) + ((q11EdgeS005G016082P02LogK : Rat) * L2.hi))) = N3.frac (112608736960) 1099511627776 := root129_rup_cert (112608736960 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G016082P02LogPositive.lo = N3.frac (56304368479) (549755813888) := by simp only [q11EdgeS005G016082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G016082P02LogPositive.hi = N3.frac (1759511515) (17179869184) := by simp only [q11EdgeS005G016082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (112608736958 : Int) * 549755813888 = (56304368479 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) / ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2))))) + ((q11EdgeS005G016082P02LogK : Rat) * L2.lo))) = q11EdgeS005G016082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (112608736960 : Int) * 17179869184 = (1759511515 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P02LogY * q11EdgeS005G016082P02LogP6) / ((1 : Rat) - (q11EdgeS005G016082P02LogY ^ 2))))) + ((q11EdgeS005G016082P02LogUp - q11EdgeS005G016082P02LogDown) / q11EdgeS005G016082P02LogDown)) + ((q11EdgeS005G016082P02LogK : Rat) * L2.hi))) = q11EdgeS005G016082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G016082P02LogValue : QI := ⟨((56304368479 : Rat) / 549755813888), ((1759511515 : Rat) / 17179869184)⟩
theorem q11EdgeS005G016082P02LogValue_exact : logI q11EdgeS005G016082P02LogArgument = q11EdgeS005G016082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082P02LogArgument q11EdgeS005G016082P02LogK q11EdgeS005G016082P02LogPositive q11EdgeS005G016082P02LogValue q11EdgeS005G016082P02LogK_exact q11EdgeS005G016082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P02LogArgument = N3.frac (31318256234825226573866207460666621478441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (31318256234825226573866207460666621478441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P02LogPositive.lo = N3.frac (56304368479) (549755813888) := by simp only [q11EdgeS005G016082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082P02LogPositive.hi = N3.frac (1759511515) (17179869184) := by simp only [q11EdgeS005G016082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082P02LogValue.lo = N3.frac (56304368479) (549755813888) := by simp only [q11EdgeS005G016082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082P02LogValue.hi = N3.frac (1759511515) (17179869184) := by simp only [q11EdgeS005G016082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (56304368479 : Int) * 549755813888 = (56304368479 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082P02LogPositive.lo = q11EdgeS005G016082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1759511515 : Int) * 17179869184 = (1759511515 : Int) * 17179869184 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082P02LogPositive.hi = q11EdgeS005G016082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082P02AtanMagnitude : Rat := ((18508351507496097229 : Rat) / 175999139655000000000)
def q11EdgeS005G016082P02AtanReduced : Rat := ((18508351507496097229 : Rat) / 175999139655000000000)
def q11EdgeS005G016082P02AtanRatio : Rat := ((18508351507496097229 : Rat) / 175999139655000000000)
def q11EdgeS005G016082P02AtanDown : Rat := ((57813202193 : Rat) / 549755813888)
def q11EdgeS005G016082P02AtanUp : Rat := ((115626404387 : Rat) / 1099511627776)
def q11EdgeS005G016082P02AtanIndex : Nat := 0
theorem q11EdgeS005G016082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082P02AtanArgument = q11EdgeS005G016082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082P02AtanArgument = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 175999139655000000000 ≤ (18508351507496097229 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G016082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P02AtanMagnitude = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18508351507496097229 : Int) * 175999139655000000000 = (18508351507496097229 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P02AtanArgument = q11EdgeS005G016082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082P02AtanMagnitude = q11EdgeS005G016082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G016082P02AtanMagnitude = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (18508351507496097229 : Int) * 1 ≤ (1 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P02AtanReduced = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18508351507496097229 : Int) * 175999139655000000000 = (18508351507496097229 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P02AtanMagnitude = q11EdgeS005G016082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P02AtanIndex_exact : atIdx q11EdgeS005G016082P02AtanReduced = q11EdgeS005G016082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G016082P02AtanReduced = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (18508351507496097229 : Int) * 8 < (1 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G016082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G016082P02AtanIndex]
theorem q11EdgeS005G016082P02AtanRatio_exact : (q11EdgeS005G016082P02AtanReduced - (q11EdgeS005G016082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082P02AtanReduced * ((q11EdgeS005G016082P02AtanIndex : Rat) / 4)) = q11EdgeS005G016082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G016082P02AtanReduced = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G016082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G016082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G016082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((18508351507496097229 : Int) * 1 - (0 : Int) * 175999139655000000000) * (175999139655000000000 : Int) = (18508351507496097229 : Int) * 175999139655000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082P02AtanReduced - ((q11EdgeS005G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (18508351507496097229) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18508351507496097229 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 175999139655000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P02AtanReduced * ((q11EdgeS005G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082P02AtanReduced * ((q11EdgeS005G016082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (18508351507496097229 : Int) * 1 * (175999139655000000000 : Int) = (18508351507496097229 : Int) * 175999139655000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082P02AtanReduced - ((q11EdgeS005G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P02AtanReduced * ((q11EdgeS005G016082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18508351507496097229) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082P02AtanRatio = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (18508351507496097229 : Int) * 175999139655000000000 = (18508351507496097229 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082P02AtanReduced - ((q11EdgeS005G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P02AtanReduced * ((q11EdgeS005G016082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082P02AtanDown_exact : rdn q11EdgeS005G016082P02AtanRatio = q11EdgeS005G016082P02AtanDown := by
  have hBridge1 : q11EdgeS005G016082P02AtanRatio = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (175999139655000000000 : Nat) := by decide +kernel
  have hInt3 : (115626404386 : Int) * 175999139655000000000 ≤ (18508351507496097229 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (18508351507496097229 : Int) * 1099511627776 < ((115626404386 : Int)+1) * 175999139655000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082P02AtanRatio) = N3.frac (115626404386) 1099511627776 := root129_rdn_cert (115626404386 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (115626404386 : Int) * 549755813888 = (57813202193 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082P02AtanRatio) = q11EdgeS005G016082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082P02AtanUp_exact : rup q11EdgeS005G016082P02AtanRatio = q11EdgeS005G016082P02AtanUp := by
  have hBridge1 : q11EdgeS005G016082P02AtanRatio = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (175999139655000000000 : Nat) := by decide +kernel
  have hInt3 : ((115626404387 : Int)-1) * 175999139655000000000 < (18508351507496097229 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (18508351507496097229 : Int) * 1099511627776 ≤ (115626404387 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082P02AtanRatio) = N3.frac (115626404387) 1099511627776 := root129_rup_cert (115626404387 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P02AtanUp = N3.frac (115626404387) (1099511627776) := by simp only [q11EdgeS005G016082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (115626404387 : Int) * 1099511627776 = (115626404387 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082P02AtanRatio) = q11EdgeS005G016082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082P02AtanH0 : Rat := ((8705790654225126973902713325733591135044780295271500842875697478916594892544518177082956270827274910492828908540207387877 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G016082P02AtanH1 : Rat := ((9573528619413969802401485014142519050546883481691298526697435051763741236267699224994286001441467 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G016082P02AtanH2 : Rat := ((18981803221217374518885477359426549283212754305635561733552493170542012837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G016082P02AtanH3 : Rat := ((8965962225194366535516194665353483911045166511615 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G016082P02AtanH4 : Rat := ((3294464706809951930358743 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G016082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P02AtanP1 : Rat := ((3342366347808700009249 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G016082P02AtanP2 : Rat := ((11171412802964067801118888391765332685544001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G016082P02AtanP3 : Rat := ((37338954210106363705767500152064908024390625608371342617296465249 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G016082P02AtanP4 : Rat := ((124800464014229489955760506132707066427991982241469810290337406596746774717241307088001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G016082P02AtanP5 : Rat := ((417128871112071312765695314684479288748363026071435095162072526417372355585817575816371074304178257956921249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G016082P02AtanP6 : Rat := ((1394197501504419743178528515406143870686278696007798400882032912662965084745891956686287320794447897399703581835914324909864632001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G016082P02AtanH6_exact : hsum (-q11EdgeS005G016082P02AtanDown ^ 2) 6 0 = q11EdgeS005G016082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge8 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (-3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082P02AtanH5_exact : hsum (-q11EdgeS005G016082P02AtanDown ^ 2) 5 1 = q11EdgeS005G016082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge8 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (-3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3342366347808700009249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH6)) = q11EdgeS005G016082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P02AtanDown ^ 2) 5 0 q11EdgeS005G016082P02AtanH6 q11EdgeS005G016082P02AtanH5 q11EdgeS005G016082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7ec93f0b73386c8e : q11EdgeS005G016082P02AtanH4 = N3.frac (3294464706809951930358743) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanH4_exact : hsum (-q11EdgeS005G016082P02AtanDown ^ 2) 4 2 = q11EdgeS005G016082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge8 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (-3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P02AtanH4 = N3.frac (3294464706809951930358743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7ec93f0b73386c8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3342366347808700009249 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3342366347808700009249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH5) = N3.frac (-3342366347808700009249) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3342366347808700009249 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3294464706809951930358743 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH5)) = N3.frac (3294464706809951930358743) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3294464706809951930358743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3294464706809951930358743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH5)) = q11EdgeS005G016082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P02AtanDown ^ 2) 4 1 q11EdgeS005G016082P02AtanH5 q11EdgeS005G016082P02AtanH4 q11EdgeS005G016082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc10dda357d1cf95 : q11EdgeS005G016082P02AtanH3 = N3.frac (8965962225194366535516194665353483911045166511615) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanH3_exact : hsum (-q11EdgeS005G016082P02AtanDown ^ 2) 3 3 = q11EdgeS005G016082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge8 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (-3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P02AtanH3 = N3.frac (8965962225194366535516194665353483911045166511615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc10dda357d1cf95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P02AtanH4 = N3.frac (3294464706809951930358743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7ec93f0b73386c8e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3342366347808700009249 : Int) * (3294464706809951930358743 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11011307970085038695586462439788181867988014007 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH4) = N3.frac (-11011307970085038695586462439788181867988014007) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11011307970085038695586462439788181867988014007 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8965962225194366535516194665353483911045166511615 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH4)) = N3.frac (8965962225194366535516194665353483911045166511615) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8965962225194366535516194665353483911045166511615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8965962225194366535516194665353483911045166511615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH4)) = q11EdgeS005G016082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P02AtanDown ^ 2) 3 2 q11EdgeS005G016082P02AtanH4 q11EdgeS005G016082P02AtanH3 q11EdgeS005G016082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6a0aaf39c52376c6 : q11EdgeS005G016082P02AtanH2 = N3.frac (18981803221217374518885477359426549283212754305635561733552493170542012837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanH2_exact : hsum (-q11EdgeS005G016082P02AtanDown ^ 2) 2 4 = q11EdgeS005G016082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge8 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (-3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P02AtanH2 = N3.frac (18981803221217374518885477359426549283212754305635561733552493170542012837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6a0aaf39c52376c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P02AtanH3 = N3.frac (8965962225194366535516194665353483911045166511615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc10dda357d1cf95
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3342366347808700009249 : Int) * (8965962225194366535516194665353483911045166511615 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-29967530417213659976733178161073054196343953044149959471604795565927135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH3) = N3.frac (-29967530417213659976733178161073054196343953044149959471604795565927135) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-29967530417213659976733178161073054196343953044149959471604795565927135 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18981803221217374518885477359426549283212754305635561733552493170542012837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH3)) = N3.frac (18981803221217374518885477359426549283212754305635561733552493170542012837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18981803221217374518885477359426549283212754305635561733552493170542012837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18981803221217374518885477359426549283212754305635561733552493170542012837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH3)) = q11EdgeS005G016082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P02AtanDown ^ 2) 2 3 q11EdgeS005G016082P02AtanH3 q11EdgeS005G016082P02AtanH2 q11EdgeS005G016082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f49b7fdf86589cca : q11EdgeS005G016082P02AtanH1 = N3.frac (9573528619413969802401485014142519050546883481691298526697435051763741236267699224994286001441467) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanH1_exact : hsum (-q11EdgeS005G016082P02AtanDown ^ 2) 1 5 = q11EdgeS005G016082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge8 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (-3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P02AtanH1 = N3.frac (9573528619413969802401485014142519050546883481691298526697435051763741236267699224994286001441467) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f49b7fdf86589cca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P02AtanH2 = N3.frac (18981803221217374518885477359426549283212754305635561733552493170542012837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6a0aaf39c52376c6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3342366347808700009249 : Int) * (18981803221217374518885477359426549283212754305635561733552493170542012837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-63444140307323733404179324239639904008287312535005962712069077277914167156675131554624976729413 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH2) = N3.frac (-63444140307323733404179324239639904008287312535005962712069077277914167156675131554624976729413) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-63444140307323733404179324239639904008287312535005962712069077277914167156675131554624976729413 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9573528619413969802401485014142519050546883481691298526697435051763741236267699224994286001441467 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH2)) = N3.frac (9573528619413969802401485014142519050546883481691298526697435051763741236267699224994286001441467) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9573528619413969802401485014142519050546883481691298526697435051763741236267699224994286001441467 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9573528619413969802401485014142519050546883481691298526697435051763741236267699224994286001441467 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH2)) = q11EdgeS005G016082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P02AtanDown ^ 2) 1 4 q11EdgeS005G016082P02AtanH2 q11EdgeS005G016082P02AtanH1 q11EdgeS005G016082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b21fd9526da3064 : q11EdgeS005G016082P02AtanH0 = N3.frac (8705790654225126973902713325733591135044780295271500842875697478916594892544518177082956270827274910492828908540207387877) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanH0_exact : hsum (-q11EdgeS005G016082P02AtanDown ^ 2) 0 6 = q11EdgeS005G016082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge8 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (-3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P02AtanH0 = N3.frac (8705790654225126973902713325733591135044780295271500842875697478916594892544518177082956270827274910492828908540207387877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0b21fd9526da3064
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P02AtanH1 = N3.frac (9573528619413969802401485014142519050546883481691298526697435051763741236267699224994286001441467) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f49b7fdf86589cca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3342366347808700009249 : Int) * (9573528619413969802401485014142519050546883481691298526697435051763741236267699224994286001441467 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-31998239887312736212286606874256662369702685346916610208516066408936367502703248104271413856003982012448914590232128283 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH1) = N3.frac (-31998239887312736212286606874256662369702685346916610208516066408936367502703248104271413856003982012448914590232128283) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-31998239887312736212286606874256662369702685346916610208516066408936367502703248104271413856003982012448914590232128283 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8705790654225126973902713325733591135044780295271500842875697478916594892544518177082956270827274910492828908540207387877 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH1)) = N3.frac (8705790654225126973902713325733591135044780295271500842875697478916594892544518177082956270827274910492828908540207387877) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8705790654225126973902713325733591135044780295271500842875697478916594892544518177082956270827274910492828908540207387877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8705790654225126973902713325733591135044780295271500842875697478916594892544518177082956270827274910492828908540207387877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P02AtanDown ^ 2)) * q11EdgeS005G016082P02AtanH1)) = q11EdgeS005G016082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P02AtanDown ^ 2) 0 5 q11EdgeS005G016082P02AtanH1 q11EdgeS005G016082P02AtanH0 q11EdgeS005G016082P02AtanH1_exact hBridge33
theorem q11EdgeS005G016082P02AtanP0_exact : (q11EdgeS005G016082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G016082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aa2a1455902d41e6 : q11EdgeS005G016082P02AtanP1 = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanP1_exact : (q11EdgeS005G016082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G016082P02AtanP1 = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa2a1455902d41e6
  have hBridge2 : q11EdgeS005G016082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge10 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3342366347808700009249 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P02AtanP0 * (q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3342366347808700009249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3342366347808700009249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P02AtanP0 * (q11EdgeS005G016082P02AtanDown ^ 2)) = q11EdgeS005G016082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02AtanDown ^ 2) 0 q11EdgeS005G016082P02AtanP0 q11EdgeS005G016082P02AtanP1 q11EdgeS005G016082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15bc600abe2d7496 : q11EdgeS005G016082P02AtanP2 = N3.frac (11171412802964067801118888391765332685544001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanP2_exact : (q11EdgeS005G016082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G016082P02AtanP2 = N3.frac (11171412802964067801118888391765332685544001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_15bc600abe2d7496
  have hBridge2 : q11EdgeS005G016082P02AtanP1 = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa2a1455902d41e6
  have hBridge3 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge10 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3342366347808700009249 : Int) * (3342366347808700009249 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11171412802964067801118888391765332685544001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P02AtanP1 * (q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (11171412802964067801118888391765332685544001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11171412802964067801118888391765332685544001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11171412802964067801118888391765332685544001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P02AtanP1 * (q11EdgeS005G016082P02AtanDown ^ 2)) = q11EdgeS005G016082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02AtanDown ^ 2) 1 q11EdgeS005G016082P02AtanP1 q11EdgeS005G016082P02AtanP2 q11EdgeS005G016082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_98ebfe0b7f602cff : q11EdgeS005G016082P02AtanP3 = N3.frac (37338954210106363705767500152064908024390625608371342617296465249) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanP3_exact : (q11EdgeS005G016082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G016082P02AtanP3 = N3.frac (37338954210106363705767500152064908024390625608371342617296465249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_98ebfe0b7f602cff
  have hBridge2 : q11EdgeS005G016082P02AtanP2 = N3.frac (11171412802964067801118888391765332685544001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_15bc600abe2d7496
  have hBridge3 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge10 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11171412802964067801118888391765332685544001 : Int) * (3342366347808700009249 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (37338954210106363705767500152064908024390625608371342617296465249 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P02AtanP2 * (q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (37338954210106363705767500152064908024390625608371342617296465249) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37338954210106363705767500152064908024390625608371342617296465249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (37338954210106363705767500152064908024390625608371342617296465249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P02AtanP2 * (q11EdgeS005G016082P02AtanDown ^ 2)) = q11EdgeS005G016082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02AtanDown ^ 2) 2 q11EdgeS005G016082P02AtanP2 q11EdgeS005G016082P02AtanP3 q11EdgeS005G016082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_311677b85ed09c36 : q11EdgeS005G016082P02AtanP4 = N3.frac (124800464014229489955760506132707066427991982241469810290337406596746774717241307088001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanP4_exact : (q11EdgeS005G016082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G016082P02AtanP4 = N3.frac (124800464014229489955760506132707066427991982241469810290337406596746774717241307088001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_311677b85ed09c36
  have hBridge2 : q11EdgeS005G016082P02AtanP3 = N3.frac (37338954210106363705767500152064908024390625608371342617296465249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_98ebfe0b7f602cff
  have hBridge3 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge10 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37338954210106363705767500152064908024390625608371342617296465249 : Int) * (3342366347808700009249 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (124800464014229489955760506132707066427991982241469810290337406596746774717241307088001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P02AtanP3 * (q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (124800464014229489955760506132707066427991982241469810290337406596746774717241307088001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124800464014229489955760506132707066427991982241469810290337406596746774717241307088001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (124800464014229489955760506132707066427991982241469810290337406596746774717241307088001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P02AtanP3 * (q11EdgeS005G016082P02AtanDown ^ 2)) = q11EdgeS005G016082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02AtanDown ^ 2) 3 q11EdgeS005G016082P02AtanP3 q11EdgeS005G016082P02AtanP4 q11EdgeS005G016082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d21014cc0f04b6c : q11EdgeS005G016082P02AtanP5 = N3.frac (417128871112071312765695314684479288748363026071435095162072526417372355585817575816371074304178257956921249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanP5_exact : (q11EdgeS005G016082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G016082P02AtanP5 = N3.frac (417128871112071312765695314684479288748363026071435095162072526417372355585817575816371074304178257956921249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d21014cc0f04b6c
  have hBridge2 : q11EdgeS005G016082P02AtanP4 = N3.frac (124800464014229489955760506132707066427991982241469810290337406596746774717241307088001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_311677b85ed09c36
  have hBridge3 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge10 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124800464014229489955760506132707066427991982241469810290337406596746774717241307088001 : Int) * (3342366347808700009249 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (417128871112071312765695314684479288748363026071435095162072526417372355585817575816371074304178257956921249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P02AtanP4 * (q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (417128871112071312765695314684479288748363026071435095162072526417372355585817575816371074304178257956921249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (417128871112071312765695314684479288748363026071435095162072526417372355585817575816371074304178257956921249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (417128871112071312765695314684479288748363026071435095162072526417372355585817575816371074304178257956921249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P02AtanP4 * (q11EdgeS005G016082P02AtanDown ^ 2)) = q11EdgeS005G016082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02AtanDown ^ 2) 4 q11EdgeS005G016082P02AtanP4 q11EdgeS005G016082P02AtanP5 q11EdgeS005G016082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_45cd63137f507d8f : q11EdgeS005G016082P02AtanP6 = N3.frac (1394197501504419743178528515406143870686278696007798400882032912662965084745891956686287320794447897399703581835914324909864632001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanP6_exact : (q11EdgeS005G016082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G016082P02AtanP6 = N3.frac (1394197501504419743178528515406143870686278696007798400882032912662965084745891956686287320794447897399703581835914324909864632001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_45cd63137f507d8f
  have hBridge2 : q11EdgeS005G016082P02AtanP5 = N3.frac (417128871112071312765695314684479288748363026071435095162072526417372355585817575816371074304178257956921249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d21014cc0f04b6c
  have hBridge3 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57813202193 : Int) * (57813202193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3342366347808700009249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P02AtanDown ^ 2) = (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanDown) := pow_two q11EdgeS005G016082P02AtanDown
  have hBridge10 : (q11EdgeS005G016082P02AtanDown ^ 2) = N3.frac (3342366347808700009249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (417128871112071312765695314684479288748363026071435095162072526417372355585817575816371074304178257956921249 : Int) * (3342366347808700009249 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1394197501504419743178528515406143870686278696007798400882032912662965084745891956686287320794447897399703581835914324909864632001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P02AtanP5 * (q11EdgeS005G016082P02AtanDown ^ 2)) = N3.frac (1394197501504419743178528515406143870686278696007798400882032912662965084745891956686287320794447897399703581835914324909864632001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1394197501504419743178528515406143870686278696007798400882032912662965084745891956686287320794447897399703581835914324909864632001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1394197501504419743178528515406143870686278696007798400882032912662965084745891956686287320794447897399703581835914324909864632001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P02AtanP5 * (q11EdgeS005G016082P02AtanDown ^ 2)) = q11EdgeS005G016082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P02AtanDown ^ 2) 5 q11EdgeS005G016082P02AtanP5 q11EdgeS005G016082P02AtanP6 q11EdgeS005G016082P02AtanP5_exact hBridge19
def q11EdgeS005G016082P02AtanSeries : QI := ⟨((1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Rat) / (45045 * 2 ^ 507)), ((1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G016082P02AtanShifted : QI := ⟨((1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Rat) / (45045 * 2 ^ 507)), ((1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G016082P02AtanPositive : QI := ⟨((1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Rat) / (45045 * 2 ^ 507)), ((1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G016082P02AtanValue : QI := ⟨((57601487223 : Rat) / 549755813888), ((7200185903 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_65efb70652a52dfd : q11EdgeS005G016082P02AtanSeries.lo = N3.frac (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d94c697fa1ca4c3 : q11EdgeS005G016082P02AtanSeries.hi = N3.frac (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanSeries_exact : atser q11EdgeS005G016082P02AtanRatio = q11EdgeS005G016082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082P02AtanRatio q11EdgeS005G016082P02AtanDown q11EdgeS005G016082P02AtanUp q11EdgeS005G016082P02AtanH0 q11EdgeS005G016082P02AtanP6 q11EdgeS005G016082P02AtanSeries
    q11EdgeS005G016082P02AtanDown_exact q11EdgeS005G016082P02AtanUp_exact q11EdgeS005G016082P02AtanH0_exact q11EdgeS005G016082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P02AtanDown = N3.frac (57813202193) (549755813888) := by simp only [q11EdgeS005G016082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P02AtanUp = N3.frac (115626404387) (1099511627776) := by simp only [q11EdgeS005G016082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P02AtanH0 = N3.frac (8705790654225126973902713325733591135044780295271500842875697478916594892544518177082956270827274910492828908540207387877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0b21fd9526da3064
  have hBridge7 : q11EdgeS005G016082P02AtanP6 = N3.frac (1394197501504419743178528515406143870686278696007798400882032912662965084745891956686287320794447897399703581835914324909864632001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_45cd63137f507d8f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (57813202193 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G016082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (57813202193 : Int) * (8705790654225126973902713325733591135044780295271500842875697478916594892544518177082956270827274910492828908540207387877 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (503309635342647015483335799811951574342336251319793520059742621914505455105747337625460729819514511779517894965990514185485378014261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanH0) = N3.frac (503309635342647015483335799811951574342336251319793520059742621914505455105747337625460729819514511779517894965990514185485378014261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57813202193 : Int) * (1394197501504419743178528515406143870686278696007798400882032912662965084745891956686287320794447897399703581835914324909864632001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (80603022051450440295521401557391511110433475923047230854975038320664710507313631718036727147581669684172782114946037015039100470133351178193 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanP6) = N3.frac (80603022051450440295521401557391511110433475923047230854975038320664710507313631718036727147581669684172782114946037015039100470133351178193) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (80603022051450440295521401557391511110433475923047230854975038320664710507313631718036727147581669684172782114946037015039100470133351178193 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (80603022051450440295521401557391511110433475923047230854975038320664710507313631718036727147581669684172782114946037015039100470133351178193 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanP6) / (13 : Rat)) = N3.frac (80603022051450440295521401557391511110433475923047230854975038320664710507313631718036727147581669684172782114946037015039100470133351178193) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((503309635342647015483335799811951574342336251319793520059742621914505455105747337625460729819514511779517894965990514185485378014261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (80603022051450440295521401557391511110433475923047230854975038320664710507313631718036727147581669684172782114946037015039100470133351178193 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanH0) - ((q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanP6) / (13 : Rat))) = N3.frac (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((503309635342647015483335799811951574342336251319793520059742621914505455105747337625460729819514511779517894965990514185485378014261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (80603022051450440295521401557391511110433475923047230854975038320664710507313631718036727147581669684172782114946037015039100470133351178193 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1977508043636565731965006830085000916086158341347166016089277436083170546552502606251700595281559398408301402765955311848394725404387401649750805165623960537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanH0) + ((q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanP6) / (13 : Rat))) = N3.frac (1977508043636565731965006830085000916086158341347166016089277436083170546552502606251700595281559398408301402765955311848394725404387401649750805165623960537) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((115626404387 : Int) * 549755813888 - (57813202193 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082P02AtanUp - q11EdgeS005G016082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1977508043636565731965006830085000916086158341347166016089277436083170546552502606251700595281559398408301402765955311848394725404387401649750805165623960537 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanH0) + ((q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P02AtanUp - q11EdgeS005G016082P02AtanDown)) = N3.frac (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G016082P02AtanSeries.lo = N3.frac (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65efb70652a52dfd
  have hBridge52 : q11EdgeS005G016082P02AtanSeries.hi = N3.frac (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d94c697fa1ca4c3
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanH0) - ((q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanP6) / (13 : Rat))) = q11EdgeS005G016082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanH0) + ((q11EdgeS005G016082P02AtanDown * q11EdgeS005G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P02AtanUp - q11EdgeS005G016082P02AtanDown)) = q11EdgeS005G016082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_139c4d67821de8e4 : q11EdgeS005G016082P02AtanShifted.lo = N3.frac (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b05991d4165618a1 : q11EdgeS005G016082P02AtanShifted.hi = N3.frac (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanShifted_exact : atanS q11EdgeS005G016082P02AtanReduced = q11EdgeS005G016082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082P02AtanReduced q11EdgeS005G016082P02AtanRatio q11EdgeS005G016082P02AtanIndex q11EdgeS005G016082P02AtanSeries q11EdgeS005G016082P02AtanShifted
    q11EdgeS005G016082P02AtanIndex_exact q11EdgeS005G016082P02AtanRatio_exact q11EdgeS005G016082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P02AtanSeries.lo = N3.frac (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65efb70652a52dfd
  have hBridge5 : q11EdgeS005G016082P02AtanSeries.hi = N3.frac (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d94c697fa1ca4c3
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G016082P02AtanSeries.lo) = N3.frac (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G016082P02AtanSeries.hi) = N3.frac (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G016082P02AtanShifted.lo = N3.frac (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_139c4d67821de8e4
  have hBridge17 : q11EdgeS005G016082P02AtanShifted.hi = N3.frac (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b05991d4165618a1
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G016082P02AtanSeries.lo) = q11EdgeS005G016082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G016082P02AtanSeries.hi) = q11EdgeS005G016082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G016082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_13a476afb280bcad : q11EdgeS005G016082P02AtanPositive.lo = N3.frac (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b21a38c7682bb65d : q11EdgeS005G016082P02AtanPositive.hi = N3.frac (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P02AtanPositive_exact : atanP q11EdgeS005G016082P02AtanMagnitude = q11EdgeS005G016082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082P02AtanMagnitude q11EdgeS005G016082P02AtanReduced q11EdgeS005G016082P02AtanShifted q11EdgeS005G016082P02AtanPositive
    q11EdgeS005G016082P02AtanReduced_exact q11EdgeS005G016082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P02AtanMagnitude = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (18508351507496097229 : Int) * 1 ≤ (1 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P02AtanShifted.lo = N3.frac (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_139c4d67821de8e4
  have hBridge10 : q11EdgeS005G016082P02AtanShifted.hi = N3.frac (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b05991d4165618a1
  have hBridge11 : q11EdgeS005G016082P02AtanPositive.lo = N3.frac (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13a476afb280bcad
  have hBridge12 : q11EdgeS005G016082P02AtanPositive.hi = N3.frac (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b21a38c7682bb65d
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G016082P02AtanShifted.lo = q11EdgeS005G016082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G016082P02AtanShifted.hi = q11EdgeS005G016082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G016082P02AtanValue_exact : atanI q11EdgeS005G016082P02AtanArgument = q11EdgeS005G016082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082P02AtanArgument q11EdgeS005G016082P02AtanMagnitude q11EdgeS005G016082P02AtanPositive q11EdgeS005G016082P02AtanValue
    q11EdgeS005G016082P02AtanMagnitude_exact q11EdgeS005G016082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P02AtanArgument = N3.frac (18508351507496097229) (175999139655000000000) := by simp only [q11EdgeS005G016082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 175999139655000000000 ≤ (18508351507496097229 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G016082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P02AtanPositive.lo = N3.frac (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13a476afb280bcad
  have hBridge10 : q11EdgeS005G016082P02AtanPositive.hi = N3.frac (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b21a38c7682bb65d
  have hInt11 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (115202974446 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) ≤ (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4695552194438736115505376375876048184474478538263035923859640810784963478494449238975330834107938543026274352550688681909595156910984120520913406241393344512 rfl
  have hInt13 : (1977508043636007153022190278533752952773365618175170712101130718773345569536940399807884911813753403889168661795043994468338149367873180683492781041959083047 : Int) * 1099511627776 < ((115202974446 : Int)+1) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14178032436944522832941872250504649903410147505130225316751541227729000919463767122588432533421066610108022055324632073112509332191020043330246084992327221247 rfl
  have hBridge14 : (rdn q11EdgeS005G016082P02AtanPositive.lo) = N3.frac (115202974446) 1099511627776 := root129_rdn_cert (115202974446 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((115202974448 : Int)-1) * ((45045 * 2 ^ 507 : Nat) : Int) < (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5309716237096359933773042402129504683802789244098177682696217006827551569320387657180672359210112943769543591237254238790460664493891796353158777990914506751 rfl
  have hInt17 : (1977508043653731157190712868910999945287334266181448926652795945054172832349173122606087355823346408712561045812939492037892254863411504929105485440480142297 : Int) * 1099511627776 ≤ (115202974448 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13563868394286899014674206224251193404081836799295083557914965031686412828637828704383091008318892209364752816638066516231643824608112367498000713242806059008 rfl
  have hBridge18 : (rup q11EdgeS005G016082P02AtanPositive.hi) = N3.frac (115202974448) 1099511627776 := root129_rup_cert (115202974448 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G016082P02AtanValue.lo = N3.frac (57601487223) (549755813888) := by simp only [q11EdgeS005G016082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G016082P02AtanValue.hi = N3.frac (7200185903) (68719476736) := by simp only [q11EdgeS005G016082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (115202974446 : Int) * 549755813888 = (57601487223 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G016082P02AtanPositive.lo) = q11EdgeS005G016082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (115202974448 : Int) * 68719476736 = (7200185903 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G016082P02AtanPositive.hi) = q11EdgeS005G016082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G016082P02 : EV := ⟨⟨((5754752639 : Rat) / 1099511627776), ((2877376321 : Rat) / 549755813888)⟩, ⟨((56304368479 : Rat) / 1099511627776), ((1759511515 : Rat) / 34359738368)⟩, ⟨((57601487223 : Rat) / 549755813888), ((7200185903 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G016082P02AtU_exact : edge q11EdgeS005G016082P02U q11EdgeS005G016082Y = q11EdgeS005G016082P02 := by
  refine q11Edge082_exact q11EdgeS005G016082P02U q11EdgeS005G016082Y q11EdgeS005G016082P02LogArgument q11EdgeS005G016082P02AtanArgument q11EdgeS005G016082P02LogValue q11EdgeS005G016082P02AtanValue q11EdgeS005G016082P02
    q11EdgeS005G016082P02LogArgument_exact q11EdgeS005G016082P02AtanArgument_exact q11EdgeS005G016082P02LogValue_exact q11EdgeS005G016082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P02U = N3.frac (18508351507496097229) (168135417552297605000) := by simp only [q11EdgeS005G016082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 168135417552297605000 ≤ (18508351507496097229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G016082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082P02LogValue.lo = N3.frac (56304368479) (549755813888) := by simp only [q11EdgeS005G016082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082P02LogValue.hi = N3.frac (1759511515) (17179869184) := by simp only [q11EdgeS005G016082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (56304368479 : Int) * (1099511627776 : Int) = (56304368479 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.lo) = N3.frac (56304368479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1759511515 : Int) * (34359738368 : Int) = (1759511515 : Int) * 2 * 17179869184 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.hi) = N3.frac (1759511515) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082P02AtanValue.lo = N3.frac (57601487223) (549755813888) := by simp only [q11EdgeS005G016082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082P02AtanValue.hi = N3.frac (7200185903) (68719476736) := by simp only [q11EdgeS005G016082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((56304368479 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1043207259297 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1043207259297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (18508351507496097229 : Int) * (-1043207259297 : Int) * (184866846639724181282336276480000 : Int) = (-19308046650240501941188926188013 : Int) * 168135417552297605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.lo) - (1 : Rat))) = N3.frac (-19308046650240501941188926188013) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (57601487223 : Int) * (288854447874569033253650432 : Int) = (31680663106551484775203125 : Int) * 33627083510459521 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082P02AtanValue.lo) = N3.frac (31680663106551484775203125) (288854447874569033253650432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-19308046650240501941188926188013 : Int) * 288854447874569033253650432 + (31680663106551484775203125 : Int) * 184866846639724181282336276480000) * (184866846639724181282336276480000 : Int) = (967577737952448314941073811987 : Int) * 184866846639724181282336276480000 * 288854447874569033253650432 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P02AtanValue.lo)) = N3.frac (967577737952448314941073811987) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1759511515 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-32600226853 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.hi) - (1 : Rat)) = N3.frac (-32600226853) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5777088957491380665073008640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (18508351507496097229 : Int) * (-32600226853 : Int) * (5777088957491380665073008640000 : Int) = (-603376457819437299677544690337 : Int) * 168135417552297605000 * 34359738368 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.hi) - (1 : Rat))) = N3.frac (-603376457819437299677544690337) (5777088957491380665073008640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (36106805984321129156706304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (7200185903 : Int) * (36106805984321129156706304 : Int) = (3960082888387685260828125 : Int) * 33627083510459521 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082P02AtanValue.hi) = N3.frac (3960082888387685260828125) (36106805984321129156706304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5777088957491380665073008640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (36106805984321129156706304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5777088957491380665073008640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-603376457819437299677544690337 : Int) * 36106805984321129156706304 + (3960082888387685260828125 : Int) * 5777088957491380665073008640000) * (5777088957491380665073008640000 : Int) = (30236804322592342054955309663 : Int) * 5777088957491380665073008640000 * 36106805984321129156706304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P02AtanValue.hi)) = N3.frac (30236804322592342054955309663) (5777088957491380665073008640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (184866846639724181282336276480000 : Nat) := by decide +kernel
  have hInt79 : (5754752639 : Int) * 184866846639724181282336276480000 ≤ (967577737952448314941073811987 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (967577737952448314941073811987 : Int) * 1099511627776 < ((5754752639 : Int)+1) * 184866846639724181282336276480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P02AtanValue.lo))) = N3.frac (5754752639) 1099511627776 := root129_rdn_cert (5754752639 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5777088957491380665073008640000 : Nat) := by decide +kernel
  have hInt83 : ((5754752642 : Int)-1) * 5777088957491380665073008640000 < (30236804322592342054955309663 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (30236804322592342054955309663 : Int) * 1099511627776 ≤ (5754752642 : Int) * 5777088957491380665073008640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P02AtanValue.hi))) = N3.frac (5754752642) 1099511627776 := root129_rup_cert (5754752642 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082P02.g.lo = N3.frac (5754752639) (1099511627776) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5754752639 : Int) * 1099511627776 = (5754752639 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P02AtanValue.lo))) = q11EdgeS005G016082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082P02.g.hi = N3.frac (2877376321) (549755813888) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5754752642 : Int) * 549755813888 = (2877376321 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P02AtanValue.hi))) = q11EdgeS005G016082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082P02.l.lo = N3.frac (56304368479) (1099511627776) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (56304368479 : Int) * 1099511627776 = (56304368479 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.lo) = q11EdgeS005G016082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082P02.l.hi = N3.frac (1759511515) (34359738368) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1759511515 : Int) * 34359738368 = (1759511515 : Int) * 34359738368 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P02LogValue.hi) = q11EdgeS005G016082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082P02.a.lo = N3.frac (57601487223) (549755813888) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (57601487223 : Int) * 549755813888 = (57601487223 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082P02AtanValue.lo = q11EdgeS005G016082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082P02.a.hi = N3.frac (7200185903) (68719476736) := by simp only [q11EdgeS005G016082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (7200185903 : Int) * 68719476736 = (7200185903 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082P02AtanValue.hi = q11EdgeS005G016082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082P02_exact : edge (q11EdgeS005G016082X - pinnedEdge 2) q11EdgeS005G016082Y = q11EdgeS005G016082P02 := by
  rw [q11EdgeS005G016082P02U_exact]
  exact q11EdgeS005G016082P02AtU_exact

end Li2Lean.P0.Q11Data
end
