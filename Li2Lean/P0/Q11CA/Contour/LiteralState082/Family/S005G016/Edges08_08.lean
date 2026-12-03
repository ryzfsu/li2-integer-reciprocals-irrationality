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

def q11EdgeS005G016082P08U : Rat := ((-107593211656727106521 : Rat) / 168135417552297605000)
def q11EdgeS005G016082P08LogArgument : Rat := ((42551996353909471232982350301444880723441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082P08AtanArgument : Rat := ((-107593211656727106521 : Rat) / 175999139655000000000)
theorem q11EdgeS005G016082P08U_exact : q11EdgeS005G016082X - pinnedEdge 8 = q11EdgeS005G016082P08U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 32 - (40 : Int) * 168135417552297605000) * (168135417552297605000 : Int) = (-107593211656727106521 : Int) * 168135417552297605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X - pinnedEdge 8) = N3.frac (-107593211656727106521) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082P08U = N3.frac (-107593211656727106521) (168135417552297605000) := by simp only [q11EdgeS005G016082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-107593211656727106521 : Int) * 168135417552297605000 = (-107593211656727106521 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X - pinnedEdge 8) = q11EdgeS005G016082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082P08LogArgument_exact : q11EdgeS005G016082P08U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082P08LogArgument := by
  have hBridge1 : q11EdgeS005G016082P08U = N3.frac (-107593211656727106521) (168135417552297605000) := by simp only [q11EdgeS005G016082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-107593211656727106521 : Int) * (-107593211656727106521 : Int) * (28269518635485465554585214488736025000000 : Int) = (11576299194609277713957350301444880723441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P08U * q11EdgeS005G016082P08U) = N3.frac (11576299194609277713957350301444880723441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08U ^ 2) = (q11EdgeS005G016082P08U * q11EdgeS005G016082P08U) := pow_two q11EdgeS005G016082P08U
  have hBridge8 : (q11EdgeS005G016082P08U ^ 2) = N3.frac (11576299194609277713957350301444880723441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11576299194609277713957350301444880723441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (42551996353909471232982350301444880723441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082P08U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (42551996353909471232982350301444880723441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082P08LogArgument = N3.frac (42551996353909471232982350301444880723441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42551996353909471232982350301444880723441 : Int) * 28269518635485465554585214488736025000000 = (42551996353909471232982350301444880723441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082P08U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082P08AtanArgument_exact : q11EdgeS005G016082P08U / q11EdgeS005G016082Y = q11EdgeS005G016082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G016082P08U = N3.frac (-107593211656727106521) (168135417552297605000) := by simp only [q11EdgeS005G016082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-107593211656727106521 : Int) * 33627083510459521 * (175999139655000000000 : Int) = (-107593211656727106521 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P08U / q11EdgeS005G016082Y) = N3.frac (-107593211656727106521) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082P08AtanArgument = N3.frac (-107593211656727106521) (175999139655000000000) := by simp only [q11EdgeS005G016082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-107593211656727106521 : Int) * 175999139655000000000 = (-107593211656727106521 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P08U / q11EdgeS005G016082Y) = q11EdgeS005G016082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082P08LogK : Int := 1
def q11EdgeS005G016082P08LogDown : Rat := ((827506392653 : Rat) / 1099511627776)
def q11EdgeS005G016082P08LogUp : Rat := ((413753196327 : Rat) / 549755813888)
def q11EdgeS005G016082P08LogY : Rat := ((-272005235123 : Rat) / 1927018020429)
theorem q11EdgeS005G016082P08LogK_exact : logRed q11EdgeS005G016082P08LogArgument = q11EdgeS005G016082P08LogK := by
  have hBridge1 : q11EdgeS005G016082P08LogArgument = N3.frac (42551996353909471232982350301444880723441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (6245335784768939871940770861179128686161 : Int) * 42551996353909471232982350301444880723441 + (-9400637802471891639651572082692647539421 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082P08LogArgument.num = (42551996353909471232982350301444880723441 : Int) ∧ q11EdgeS005G016082P08LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (6245335784768939871940770861179128686161) (-9400637802471891639651572082692647539421) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 42551996353909471232982350301444880723441 := by decide +kernel
  have hInt6 : (42551996353909471232982350301444880723441 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 42551996353909471232982350301444880723441 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (42551996353909471232982350301444880723441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (42551996353909471232982350301444880723441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P08LogArgument / pow2z (0 : Int)) = N3.frac (42551996353909471232982350301444880723441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4 : Int) * 28269518635485465554585214488736025000000 < (42551996353909471232982350301444880723441 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G016082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 42551996353909471232982350301444880723441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G016082P08LogArgument (0) he hBridge42
theorem q11EdgeS005G016082P08LogDown_exact : rdn (q11EdgeS005G016082P08LogArgument / pow2z q11EdgeS005G016082P08LogK) = q11EdgeS005G016082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P08LogArgument = N3.frac (42551996353909471232982350301444880723441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56539037270970931109170428977472050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42551996353909471232982350301444880723441 : Int) * 1 * (56539037270970931109170428977472050000000 : Int) = (42551996353909471232982350301444880723441 : Int) * 28269518635485465554585214488736025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P08LogArgument / pow2z q11EdgeS005G016082P08LogK) = N3.frac (42551996353909471232982350301444880723441) (56539037270970931109170428977472050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56539037270970931109170428977472050000000 : Nat) := by decide +kernel
  have hInt17 : (827506392653 : Int) * 56539037270970931109170428977472050000000 ≤ (42551996353909471232982350301444880723441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (42551996353909471232982350301444880723441 : Int) * 1099511627776 < ((827506392653 : Int)+1) * 56539037270970931109170428977472050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082P08LogArgument / pow2z q11EdgeS005G016082P08LogK)) = N3.frac (827506392653) 1099511627776 := root129_rdn_cert (827506392653 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P08LogDown = N3.frac (827506392653) (1099511627776) := by simp only [q11EdgeS005G016082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (827506392653 : Int) * 1099511627776 = (827506392653 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082P08LogArgument / pow2z q11EdgeS005G016082P08LogK)) = q11EdgeS005G016082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P08LogUp_exact : rup (q11EdgeS005G016082P08LogArgument / pow2z q11EdgeS005G016082P08LogK) = q11EdgeS005G016082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P08LogArgument = N3.frac (42551996353909471232982350301444880723441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56539037270970931109170428977472050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42551996353909471232982350301444880723441 : Int) * 1 * (56539037270970931109170428977472050000000 : Int) = (42551996353909471232982350301444880723441 : Int) * 28269518635485465554585214488736025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P08LogArgument / pow2z q11EdgeS005G016082P08LogK) = N3.frac (42551996353909471232982350301444880723441) (56539037270970931109170428977472050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56539037270970931109170428977472050000000 : Nat) := by decide +kernel
  have hInt17 : ((827506392654 : Int)-1) * 56539037270970931109170428977472050000000 < (42551996353909471232982350301444880723441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (42551996353909471232982350301444880723441 : Int) * 1099511627776 ≤ (827506392654 : Int) * 56539037270970931109170428977472050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082P08LogArgument / pow2z q11EdgeS005G016082P08LogK)) = N3.frac (827506392654) 1099511627776 := root129_rup_cert (827506392654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P08LogUp = N3.frac (413753196327) (549755813888) := by simp only [q11EdgeS005G016082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (827506392654 : Int) * 549755813888 = (413753196327 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082P08LogArgument / pow2z q11EdgeS005G016082P08LogK)) = q11EdgeS005G016082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P08LogY_exact : logCoordinate q11EdgeS005G016082P08LogDown = q11EdgeS005G016082P08LogY := by
  have hBridge1 : q11EdgeS005G016082P08LogDown = N3.frac (827506392653) (1099511627776) := by simp only [q11EdgeS005G016082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((827506392653 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272005235123 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082P08LogDown - (1 : Rat)) = N3.frac (-272005235123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((827506392653 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1927018020429 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P08LogDown + (1 : Rat)) = N3.frac (1927018020429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-272005235123 : Int) * 1099511627776 * (1927018020429 : Int) = (-272005235123 : Int) * 1099511627776 * (1927018020429 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082P08LogDown - (1 : Rat)) / (q11EdgeS005G016082P08LogDown + (1 : Rat))) = N3.frac (-272005235123) (1927018020429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082P08LogDown = ((q11EdgeS005G016082P08LogDown - (1 : Rat)) / (q11EdgeS005G016082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082P08LogDown = N3.frac (-272005235123) (1927018020429) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-272005235123 : Int) * 1927018020429 = (-272005235123 : Int) * 1927018020429 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082P08LogDown = q11EdgeS005G016082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082P08LogH0 : Rat := ((273670532833496827687965375173434788391254719483696394279184801125222841368783780014221180030100957885760553679356761782088812 : Rat) / 271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385)
def q11EdgeS005G016082P08LogH1 : Rat := ((24697947339059736828580347387475328489785134035282855142042345744138339185522570770641822953664982763 : Rat) / 73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985)
def q11EdgeS005G016082P08LogH2 : Rat := ((3999802071608070935537229111340070981789497036666591633350113384996147108192 : Rat) / 19714028736507240274960374916435137432355506086509024636579559644683056454585)
def q11EdgeS005G016082P08LogH3 : Rat := ((154071502970963454956633116075619723287723534137895 : Rat) / 1061778260336694679612197447256452060769600398145437)
def q11EdgeS005G016082P08LogH4 : Rat := ((4612584954783109676690068 : Rat) / 40847382961639120474784451)
def q11EdgeS005G016082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P08LogP1 : Rat := ((73986847934318512825129 : Rat) / 3713398451058101861344041)
def q11EdgeS005G016082P08LogP2 : Rat := ((5474053667255971588271797564286743656933866641 : Rat) / 13789328056320710124833733081252624165838966209681)
def q11EdgeS005G016082P08LogP3 : Rat := ((405007976263566161253355406681491099562521207580316196327742639621689 : Rat) / 51205269445473351363533441341389967356767548276646817237868986090085860921)
def q11EdgeS005G016082P08LogP4 : Rat := ((29965263551998551311919616752933421361819538963690829755130367065041132054585665895172622881 : Rat) / 190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761)
def q11EdgeS005G016082P08LogP5 : Rat := ((2217035397733493838452974998303318681147421204492578268334310383525016873273427677025561274460295114730964217176649 : Rat) / 706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201)
def q11EdgeS005G016082P08LogP6 : Rat := ((164031460837109371092089314295284918671120079307828173450019520951782954128963754964990781067987963863438179209176116976280308381039212721 : Rat) / 2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241)
theorem q11EdgeS005G016082P08LogH6_exact : hsum (q11EdgeS005G016082P08LogY ^ 2) 6 0 = q11EdgeS005G016082P08LogH6 := by
  have hBridge1 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge8 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082P08LogH5_exact : hsum (q11EdgeS005G016082P08LogY ^ 2) 5 1 = q11EdgeS005G016082P08LogH5 := by
  have hBridge1 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge8 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73986847934318512825129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3713398451058101861344041 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH6)) = q11EdgeS005G016082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 5 0 q11EdgeS005G016082P08LogH6 q11EdgeS005G016082P08LogH5 q11EdgeS005G016082P08LogH6_exact hBridge32
theorem q11EdgeS005G016082P08LogH4_exact : hsum (q11EdgeS005G016082P08LogY ^ 2) 4 2 = q11EdgeS005G016082P08LogH4 := by
  have hBridge1 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge8 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P08LogH4 = N3.frac (4612584954783109676690068) (40847382961639120474784451) := by simp only [q11EdgeS005G016082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40847382961639120474784451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73986847934318512825129 : Int) * (1 : Int) * (40847382961639120474784451 : Int) = (73986847934318512825129 : Int) * 3713398451058101861344041 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH5) = N3.frac (73986847934318512825129) (40847382961639120474784451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40847382961639120474784451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40847382961639120474784451 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40847382961639120474784451 + (73986847934318512825129 : Int) * 9) * (40847382961639120474784451 : Int) = (4612584954783109676690068 : Int) * 9 * 40847382961639120474784451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH5)) = N3.frac (4612584954783109676690068) (40847382961639120474784451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40847382961639120474784451 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40847382961639120474784451 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4612584954783109676690068 : Int) * 40847382961639120474784451 = (4612584954783109676690068 : Int) * 40847382961639120474784451 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH5)) = q11EdgeS005G016082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 4 1 q11EdgeS005G016082P08LogH5 q11EdgeS005G016082P08LogH4 q11EdgeS005G016082P08LogH5_exact hBridge32
theorem q11EdgeS005G016082P08LogH3_exact : hsum (q11EdgeS005G016082P08LogY ^ 2) 3 3 = q11EdgeS005G016082P08LogH3 := by
  have hBridge1 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge8 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P08LogH3 = N3.frac (154071502970963454956633116075619723287723534137895) (1061778260336694679612197447256452060769600398145437) := by simp only [q11EdgeS005G016082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P08LogH4 = N3.frac (4612584954783109676690068) (40847382961639120474784451) := by simp only [q11EdgeS005G016082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40847382961639120474784451 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (151682608619527811373171063893778865824228628306491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73986847934318512825129 : Int) * (4612584954783109676690068 : Int) * (151682608619527811373171063893778865824228628306491 : Int) = (341270621633663369066007454548693923356415118772 : Int) * 3713398451058101861344041 * 40847382961639120474784451 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH4) = N3.frac (341270621633663369066007454548693923356415118772) (151682608619527811373171063893778865824228628306491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (151682608619527811373171063893778865824228628306491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1061778260336694679612197447256452060769600398145437 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 151682608619527811373171063893778865824228628306491 + (341270621633663369066007454548693923356415118772 : Int) * 7) * (1061778260336694679612197447256452060769600398145437 : Int) = (154071502970963454956633116075619723287723534137895 : Int) * 7 * 151682608619527811373171063893778865824228628306491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH4)) = N3.frac (154071502970963454956633116075619723287723534137895) (1061778260336694679612197447256452060769600398145437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1061778260336694679612197447256452060769600398145437 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1061778260336694679612197447256452060769600398145437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (154071502970963454956633116075619723287723534137895 : Int) * 1061778260336694679612197447256452060769600398145437 = (154071502970963454956633116075619723287723534137895 : Int) * 1061778260336694679612197447256452060769600398145437 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH4)) = q11EdgeS005G016082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 3 2 q11EdgeS005G016082P08LogH4 q11EdgeS005G016082P08LogH3 q11EdgeS005G016082P08LogH4_exact hBridge32
theorem q11EdgeS005G016082P08LogH2_exact : hsum (q11EdgeS005G016082P08LogY ^ 2) 2 4 = q11EdgeS005G016082P08LogH2 := by
  have hBridge1 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge8 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P08LogH2 = N3.frac (3999802071608070935537229111340070981789497036666591633350113384996147108192) (19714028736507240274960374916435137432355506086509024636579559644683056454585) := by simp only [q11EdgeS005G016082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P08LogH3 = N3.frac (154071502970963454956633116075619723287723534137895) (1061778260336694679612197447256452060769600398145437) := by simp only [q11EdgeS005G016082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1061778260336694679612197447256452060769600398145437 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3942805747301448054992074983287027486471101217301804927315911928936611290917 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73986847934318512825129 : Int) * (154071502970963454956633116075619723287723534137895 : Int) * (3942805747301448054992074983287027486471101217301804927315911928936611290917 : Int) = (11399264861324576109030825610608699063679163872957341206840291211907163455 : Int) * 3713398451058101861344041 * 1061778260336694679612197447256452060769600398145437 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH3) = N3.frac (11399264861324576109030825610608699063679163872957341206840291211907163455) (3942805747301448054992074983287027486471101217301804927315911928936611290917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3942805747301448054992074983287027486471101217301804927315911928936611290917 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19714028736507240274960374916435137432355506086509024636579559644683056454585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3942805747301448054992074983287027486471101217301804927315911928936611290917 + (11399264861324576109030825610608699063679163872957341206840291211907163455 : Int) * 5) * (19714028736507240274960374916435137432355506086509024636579559644683056454585 : Int) = (3999802071608070935537229111340070981789497036666591633350113384996147108192 : Int) * 5 * 3942805747301448054992074983287027486471101217301804927315911928936611290917 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH3)) = N3.frac (3999802071608070935537229111340070981789497036666591633350113384996147108192) (19714028736507240274960374916435137432355506086509024636579559644683056454585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19714028736507240274960374916435137432355506086509024636579559644683056454585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19714028736507240274960374916435137432355506086509024636579559644683056454585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3999802071608070935537229111340070981789497036666591633350113384996147108192 : Int) * 19714028736507240274960374916435137432355506086509024636579559644683056454585 = (3999802071608070935537229111340070981789497036666591633350113384996147108192 : Int) * 19714028736507240274960374916435137432355506086509024636579559644683056454585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH3)) = q11EdgeS005G016082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 2 3 q11EdgeS005G016082P08LogH3 q11EdgeS005G016082P08LogH2 q11EdgeS005G016082P08LogH3_exact hBridge32
theorem q11EdgeS005G016082P08LogH1_exact : hsum (q11EdgeS005G016082P08LogY ^ 2) 1 5 = q11EdgeS005G016082P08LogH1 := by
  have hBridge1 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge8 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P08LogH1 = N3.frac (24697947339059736828580347387475328489785134035282855142042345744138339185522570770641822953664982763) (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985) := by simp only [q11EdgeS005G016082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P08LogH2 = N3.frac (3999802071608070935537229111340070981789497036666591633350113384996147108192) (19714028736507240274960374916435137432355506086509024636579559644683056454585) := by simp only [q11EdgeS005G016082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19714028736507240274960374916435137432355506086509024636579559644683056454585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73986847934318512825129 : Int) * (3999802071608070935537229111340070981789497036666591633350113384996147108192 : Int) * (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 : Int) = (295932747639438511412462800290151583578035068549667902847880171799357632418722949731538317539356768 : Int) * 3713398451058101861344041 * 19714028736507240274960374916435137432355506086509024636579559644683056454585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH2) = N3.frac (295932747639438511412462800290151583578035068549667902847880171799357632418722949731538317539356768) (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 + (295932747639438511412462800290151583578035068549667902847880171799357632418722949731538317539356768 : Int) * 3) * (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 : Int) = (24697947339059736828580347387475328489785134035282855142042345744138339185522570770641822953664982763 : Int) * 3 * 73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH2)) = N3.frac (24697947339059736828580347387475328489785134035282855142042345744138339185522570770641822953664982763) (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24697947339059736828580347387475328489785134035282855142042345744138339185522570770641822953664982763 : Int) * 73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 = (24697947339059736828580347387475328489785134035282855142042345744138339185522570770641822953664982763 : Int) * 73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH2)) = q11EdgeS005G016082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 1 4 q11EdgeS005G016082P08LogH2 q11EdgeS005G016082P08LogH1 q11EdgeS005G016082P08LogH2_exact hBridge32
theorem q11EdgeS005G016082P08LogH0_exact : hsum (q11EdgeS005G016082P08LogY ^ 2) 0 6 = q11EdgeS005G016082P08LogH0 := by
  have hBridge1 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge8 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P08LogH0 = N3.frac (273670532833496827687965375173434788391254719483696394279184801125222841368783780014221180030100957885760553679356761782088812) (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385) := by simp only [q11EdgeS005G016082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P08LogH1 = N3.frac (24697947339059736828580347387475328489785134035282855142042345744138339185522570770641822953664982763) (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985) := by simp only [q11EdgeS005G016082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73986847934318512825129 : Int) * (24697947339059736828580347387475328489785134035282855142042345744138339185522570770641822953664982763 : Int) * (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 : Int) = (1827323274064819300260084772085797678387183585510349158131400878916124545304487550138012585325713773388346634566442218251427 : Int) * 3713398451058101861344041 * 73206043774260894951503653761555530718621296900199561717583396717016944659311543462730853908376877985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH1) = N3.frac (1827323274064819300260084772085797678387183585510349158131400878916124545304487550138012585325713773388346634566442218251427) (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 + (1827323274064819300260084772085797678387183585510349158131400878916124545304487550138012585325713773388346634566442218251427 : Int) * 1) * (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 : Int) = (273670532833496827687965375173434788391254719483696394279184801125222841368783780014221180030100957885760553679356761782088812 : Int) * 1 * 271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH1)) = N3.frac (273670532833496827687965375173434788391254719483696394279184801125222841368783780014221180030100957885760553679356761782088812) (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (273670532833496827687965375173434788391254719483696394279184801125222841368783780014221180030100957885760553679356761782088812 : Int) * 271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 = (273670532833496827687965375173434788391254719483696394279184801125222841368783780014221180030100957885760553679356761782088812 : Int) * 271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P08LogY ^ 2) * q11EdgeS005G016082P08LogH1)) = q11EdgeS005G016082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 0 5 q11EdgeS005G016082P08LogH1 q11EdgeS005G016082P08LogH0 q11EdgeS005G016082P08LogH1_exact hBridge32
theorem q11EdgeS005G016082P08LogP0_exact : (q11EdgeS005G016082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P08LogP0 := by
  have hBridge1 : q11EdgeS005G016082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082P08LogP1_exact : (q11EdgeS005G016082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P08LogP1 := by
  have hBridge1 : q11EdgeS005G016082P08LogP1 = N3.frac (73986847934318512825129) (3713398451058101861344041) := by simp only [q11EdgeS005G016082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge10 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (73986847934318512825129 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1 * 3713398451058101861344041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P08LogP0 * (q11EdgeS005G016082P08LogY ^ 2)) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (73986847934318512825129 : Int) * 3713398451058101861344041 = (73986847934318512825129 : Int) * 3713398451058101861344041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P08LogP0 * (q11EdgeS005G016082P08LogY ^ 2)) = q11EdgeS005G016082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 0 q11EdgeS005G016082P08LogP0 q11EdgeS005G016082P08LogP1 q11EdgeS005G016082P08LogP0_exact hBridge19
theorem q11EdgeS005G016082P08LogP2_exact : (q11EdgeS005G016082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P08LogP2 := by
  have hBridge1 : q11EdgeS005G016082P08LogP2 = N3.frac (5474053667255971588271797564286743656933866641) (13789328056320710124833733081252624165838966209681) := by simp only [q11EdgeS005G016082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P08LogP1 = N3.frac (73986847934318512825129) (3713398451058101861344041) := by simp only [q11EdgeS005G016082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge10 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge9.trans hBridge8
  have hInt11 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13789328056320710124833733081252624165838966209681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73986847934318512825129 : Int) * (73986847934318512825129 : Int) * (13789328056320710124833733081252624165838966209681 : Int) = (5474053667255971588271797564286743656933866641 : Int) * 3713398451058101861344041 * 3713398451058101861344041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P08LogP1 * (q11EdgeS005G016082P08LogY ^ 2)) = N3.frac (5474053667255971588271797564286743656933866641) (13789328056320710124833733081252624165838966209681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13789328056320710124833733081252624165838966209681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13789328056320710124833733081252624165838966209681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5474053667255971588271797564286743656933866641 : Int) * 13789328056320710124833733081252624165838966209681 = (5474053667255971588271797564286743656933866641 : Int) * 13789328056320710124833733081252624165838966209681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P08LogP1 * (q11EdgeS005G016082P08LogY ^ 2)) = q11EdgeS005G016082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 1 q11EdgeS005G016082P08LogP1 q11EdgeS005G016082P08LogP2 q11EdgeS005G016082P08LogP1_exact hBridge19
theorem q11EdgeS005G016082P08LogP3_exact : (q11EdgeS005G016082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P08LogP3 := by
  have hBridge1 : q11EdgeS005G016082P08LogP3 = N3.frac (405007976263566161253355406681491099562521207580316196327742639621689) (51205269445473351363533441341389967356767548276646817237868986090085860921) := by simp only [q11EdgeS005G016082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P08LogP2 = N3.frac (5474053667255971588271797564286743656933866641) (13789328056320710124833733081252624165838966209681) := by simp only [q11EdgeS005G016082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge10 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge9.trans hBridge8
  have hInt11 : (13789328056320710124833733081252624165838966209681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51205269445473351363533441341389967356767548276646817237868986090085860921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5474053667255971588271797564286743656933866641 : Int) * (73986847934318512825129 : Int) * (51205269445473351363533441341389967356767548276646817237868986090085860921 : Int) = (405007976263566161253355406681491099562521207580316196327742639621689 : Int) * 13789328056320710124833733081252624165838966209681 * 3713398451058101861344041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P08LogP2 * (q11EdgeS005G016082P08LogY ^ 2)) = N3.frac (405007976263566161253355406681491099562521207580316196327742639621689) (51205269445473351363533441341389967356767548276646817237868986090085860921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51205269445473351363533441341389967356767548276646817237868986090085860921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51205269445473351363533441341389967356767548276646817237868986090085860921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (405007976263566161253355406681491099562521207580316196327742639621689 : Int) * 51205269445473351363533441341389967356767548276646817237868986090085860921 = (405007976263566161253355406681491099562521207580316196327742639621689 : Int) * 51205269445473351363533441341389967356767548276646817237868986090085860921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P08LogP2 * (q11EdgeS005G016082P08LogY ^ 2)) = q11EdgeS005G016082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 2 q11EdgeS005G016082P08LogP2 q11EdgeS005G016082P08LogP3 q11EdgeS005G016082P08LogP2_exact hBridge19
theorem q11EdgeS005G016082P08LogP4_exact : (q11EdgeS005G016082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P08LogP4 := by
  have hBridge1 : q11EdgeS005G016082P08LogP4 = N3.frac (29965263551998551311919616752933421361819538963690829755130367065041132054585665895172622881) (190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761) := by simp only [q11EdgeS005G016082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P08LogP3 = N3.frac (405007976263566161253355406681491099562521207580316196327742639621689) (51205269445473351363533441341389967356767548276646817237868986090085860921) := by simp only [q11EdgeS005G016082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge10 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge9.trans hBridge8
  have hInt11 : (51205269445473351363533441341389967356767548276646817237868986090085860921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (405007976263566161253355406681491099562521207580316196327742639621689 : Int) * (73986847934318512825129 : Int) * (190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761 : Int) = (29965263551998551311919616752933421361819538963690829755130367065041132054585665895172622881 : Int) * 51205269445473351363533441341389967356767548276646817237868986090085860921 * 3713398451058101861344041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P08LogP3 * (q11EdgeS005G016082P08LogY ^ 2)) = N3.frac (29965263551998551311919616752933421361819538963690829755130367065041132054585665895172622881) (190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29965263551998551311919616752933421361819538963690829755130367065041132054585665895172622881 : Int) * 190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761 = (29965263551998551311919616752933421361819538963690829755130367065041132054585665895172622881 : Int) * 190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P08LogP3 * (q11EdgeS005G016082P08LogY ^ 2)) = q11EdgeS005G016082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 3 q11EdgeS005G016082P08LogP3 q11EdgeS005G016082P08LogP4 q11EdgeS005G016082P08LogP3_exact hBridge19
theorem q11EdgeS005G016082P08LogP5_exact : (q11EdgeS005G016082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P08LogP5 := by
  have hBridge1 : q11EdgeS005G016082P08LogP5 = N3.frac (2217035397733493838452974998303318681147421204492578268334310383525016873273427677025561274460295114730964217176649) (706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201) := by simp only [q11EdgeS005G016082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P08LogP4 = N3.frac (29965263551998551311919616752933421361819538963690829755130367065041132054585665895172622881) (190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761) := by simp only [q11EdgeS005G016082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge10 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge9.trans hBridge8
  have hInt11 : (190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29965263551998551311919616752933421361819538963690829755130367065041132054585665895172622881 : Int) * (73986847934318512825129 : Int) * (706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201 : Int) = (2217035397733493838452974998303318681147421204492578268334310383525016873273427677025561274460295114730964217176649 : Int) * 190145568244833493380528970809235144723691680260258601863852978485758297816393619383716503658121761 * 3713398451058101861344041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P08LogP4 * (q11EdgeS005G016082P08LogY ^ 2)) = N3.frac (2217035397733493838452974998303318681147421204492578268334310383525016873273427677025561274460295114730964217176649) (706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2217035397733493838452974998303318681147421204492578268334310383525016873273427677025561274460295114730964217176649 : Int) * 706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201 = (2217035397733493838452974998303318681147421204492578268334310383525016873273427677025561274460295114730964217176649 : Int) * 706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P08LogP4 * (q11EdgeS005G016082P08LogY ^ 2)) = q11EdgeS005G016082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 4 q11EdgeS005G016082P08LogP4 q11EdgeS005G016082P08LogP5 q11EdgeS005G016082P08LogP4_exact hBridge19
theorem q11EdgeS005G016082P08LogP6_exact : (q11EdgeS005G016082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P08LogP6 := by
  have hBridge1 : q11EdgeS005G016082P08LogP6 = N3.frac (164031460837109371092089314295284918671120079307828173450019520951782954128963754964990781067987963863438179209176116976280308381039212721) (2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241) := by simp only [q11EdgeS005G016082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P08LogP5 = N3.frac (2217035397733493838452974998303318681147421204492578268334310383525016873273427677025561274460295114730964217176649) (706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201) := by simp only [q11EdgeS005G016082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge10 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge9.trans hBridge8
  have hInt11 : (706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2217035397733493838452974998303318681147421204492578268334310383525016873273427677025561274460295114730964217176649 : Int) * (73986847934318512825129 : Int) * (2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241 : Int) = (164031460837109371092089314295284918671120079307828173450019520951782954128963754964990781067987963863438179209176116976280308381039212721 : Int) * 706086258595927294513520234808698677176279314021262454859878961678718744996050110296319915440974660032135602713741089776201 * 3713398451058101861344041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P08LogP5 * (q11EdgeS005G016082P08LogY ^ 2)) = N3.frac (164031460837109371092089314295284918671120079307828173450019520951782954128963754964990781067987963863438179209176116976280308381039212721) (2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (164031460837109371092089314295284918671120079307828173450019520951782954128963754964990781067987963863438179209176116976280308381039212721 : Int) * 2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241 = (164031460837109371092089314295284918671120079307828173450019520951782954128963754964990781067987963863438179209176116976280308381039212721 : Int) * 2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P08LogP5 * (q11EdgeS005G016082P08LogY ^ 2)) = q11EdgeS005G016082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08LogY ^ 2) 5 q11EdgeS005G016082P08LogP5 q11EdgeS005G016082P08LogP6 q11EdgeS005G016082P08LogP5_exact hBridge19
def q11EdgeS005G016082P08LogPositive : QI := ⟨((224818587055 : Rat) / 549755813888), ((56204646769 : Rat) / 137438953472)⟩
theorem q11EdgeS005G016082P08LogPositive_exact : logPos q11EdgeS005G016082P08LogArgument q11EdgeS005G016082P08LogK = q11EdgeS005G016082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082P08LogArgument q11EdgeS005G016082P08LogK q11EdgeS005G016082P08LogDown q11EdgeS005G016082P08LogUp q11EdgeS005G016082P08LogY q11EdgeS005G016082P08LogH0 q11EdgeS005G016082P08LogP6 q11EdgeS005G016082P08LogPositive
    q11EdgeS005G016082P08LogDown_exact q11EdgeS005G016082P08LogUp_exact q11EdgeS005G016082P08LogY_exact q11EdgeS005G016082P08LogH0_exact q11EdgeS005G016082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P08LogDown = N3.frac (827506392653) (1099511627776) := by simp only [q11EdgeS005G016082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P08LogUp = N3.frac (413753196327) (549755813888) := by simp only [q11EdgeS005G016082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P08LogY = N3.frac (-272005235123) (1927018020429) := by simp only [q11EdgeS005G016082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082P08LogH0 = N3.frac (273670532833496827687965375173434788391254719483696394279184801125222841368783780014221180030100957885760553679356761782088812) (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385) := by simp only [q11EdgeS005G016082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P08LogP6 = N3.frac (164031460837109371092089314295284918671120079307828173450019520951782954128963754964990781067987963863438179209176116976280308381039212721) (2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241) := by simp only [q11EdgeS005G016082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (827506392653 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1927018020429 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-272005235123 : Int) * 1 < (0 : Int) * 1927018020429 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G016082P08LogY) = N3.frac (272005235123) (1927018020429) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272005235123) (1927018020429))
  have hInt18 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-272005235123 : Int) * (273670532833496827687965375173434788391254719483696394279184801125222841368783780014221180030100957885760553679356761782088812 : Int) * (523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165 : Int) = (-74439817629611996025539638351533036519870990890146246891056973934834233932286163235316940357814123267143820377232098739936967798127743876 : Int) * 1927018020429 * 271843209559432008387705290401348990712867535898186045121053400246306716823479292464083167444775244112372207044790319563837385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogH0) = N3.frac (-74439817629611996025539638351533036519870990890146246891056973934834233932286163235316940357814123267143820377232098739936967798127743876) (523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-74439817629611996025539638351533036519870990890146246891056973934834233932286163235316940357814123267143820377232098739936967798127743876 : Int) * (523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165 : Int) = (-148879635259223992051079276703066073039741981780292493782113947869668467864572326470633880715628246534287640754464197479873935596255487752 : Int) * 1 * 523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogH0)) = N3.frac (-148879635259223992051079276703066073039741981780292493782113947869668467864572326470633880715628246534287640754464197479873935596255487752) (523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5052601974978819437528264155515995840504648832898472407724100110657631162312617592027771952560506561164757939887325489257631090272502071909680022842491584195389 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (272005235123 : Int) * (164031460837109371092089314295284918671120079307828173450019520951782954128963754964990781067987963863438179209176116976280308381039212721 : Int) * (5052601974978819437528264155515995840504648832898472407724100110657631162312617592027771952560506561164757939887325489257631090272502071909680022842491584195389 : Int) = (44617416072567100887570413220204819353413949881892209413756185885429547183912309833597276037925483159208529398966959897249277095139518531258417599683 : Int) * 1927018020429 * 2621979618983526776249000083821309986787413045865898135735975012017219165473725341727496549803623809028523420769095320524137702546054549877754968241 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) = N3.frac (44617416072567100887570413220204819353413949881892209413756185885429547183912309833597276037925483159208529398966959897249277095139518531258417599683) (5052601974978819437528264155515995840504648832898472407724100110657631162312617592027771952560506561164757939887325489257631090272502071909680022842491584195389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1927018020429 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-272005235123 : Int) * (-272005235123 : Int) * (3713398451058101861344041 : Int) = (73986847934318512825129 : Int) * 1927018020429 * 1927018020429 := by decide +kernel
  have hBridge37 : (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) = N3.frac (73986847934318512825129) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G016082P08LogY ^ 2) = (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogY) := pow_two q11EdgeS005G016082P08LogY
  have hBridge39 : (q11EdgeS005G016082P08LogY ^ 2) = N3.frac (73986847934318512825129) (3713398451058101861344041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3713398451058101861344041 - (73986847934318512825129 : Int) * 1) * (3713398451058101861344041 : Int) = (3639411603123783348518912 : Int) * 1 * 3713398451058101861344041 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2)) = N3.frac (3639411603123783348518912) (3713398451058101861344041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5052601974978819437528264155515995840504648832898472407724100110657631162312617592027771952560506561164757939887325489257631090272502071909680022842491584195389 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3713398451058101861344041 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4951932440340306114740912691745936324123987468386515447435073692268122960821552741636390012461606320525780641773395607643349686766613747426797007969430271950848 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3639411603123783348518912 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (44617416072567100887570413220204819353413949881892209413756185885429547183912309833597276037925483159208529398966959897249277095139518531258417599683 : Int) * 3713398451058101861344041 * (4951932440340306114740912691745936324123987468386515447435073692268122960821552741636390012461606320525780641773395607643349686766613747426797007969430271950848 : Int) = (44617416072567100887570413220204819353413949881892209413756185885429547183912309833597276037925483159208529398966959897249277095139518531258417599683 : Int) * 5052601974978819437528264155515995840504648832898472407724100110657631162312617592027771952560506561164757939887325489257631090272502071909680022842491584195389 * (3639411603123783348518912 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) / ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2))) = N3.frac (44617416072567100887570413220204819353413949881892209413756185885429547183912309833597276037925483159208529398966959897249277095139518531258417599683) (4951932440340306114740912691745936324123987468386515447435073692268122960821552741636390012461606320525780641773395607643349686766613747426797007969430271950848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4951932440340306114740912691745936324123987468386515447435073692268122960821552741636390012461606320525780641773395607643349686766613747426797007969430271950848 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2475966220170153057370456345872968162061993734193257723717536846134061480410776370818195006230803160262890320886697803821674843383306873713398503984715135975424 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (44617416072567100887570413220204819353413949881892209413756185885429547183912309833597276037925483159208529398966959897249277095139518531258417599683 : Int) * (2475966220170153057370456345872968162061993734193257723717536846134061480410776370818195006230803160262890320886697803821674843383306873713398503984715135975424 : Int) = (44617416072567100887570413220204819353413949881892209413756185885429547183912309833597276037925483159208529398966959897249277095139518531258417599683 : Int) * 1 * 4951932440340306114740912691745936324123987468386515447435073692268122960821552741636390012461606320525780641773395607643349686766613747426797007969430271950848 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) / ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2)))) = N3.frac (44617416072567100887570413220204819353413949881892209413756185885429547183912309833597276037925483159208529398966959897249277095139518531258417599683) (2475966220170153057370456345872968162061993734193257723717536846134061480410776370818195006230803160262890320886697803821674843383306873713398503984715135975424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G016082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G016082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G016082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((413753196327 : Int) * 1099511627776 - (827506392653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G016082P08LogUp - q11EdgeS005G016082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (827506392653 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (827506392653 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (827506392653 : Int) = (1 : Int) * 1099511627776 * (827506392653 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082P08LogUp - q11EdgeS005G016082P08LogDown) / q11EdgeS005G016082P08LogDown) = N3.frac (1) (827506392653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2475966220170153057370456345872968162061993734193257723717536846134061480410776370818195006230803160262890320886697803821674843383306873713398503984715135975424 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (953246994765508927087625693161092742393867587664404223631251685761613669958148902765005077398859216701212773541378654471344814702573146379658424034115327350538240 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-148879635259223992051079276703066073039741981780292493782113947869668467864572326470633880715628246534287640754464197479873935596255487752 : Int) * 2475966220170153057370456345872968162061993734193257723717536846134061480410776370818195006230803160262890320886697803821674843383306873713398503984715135975424 - (44617416072567100887570413220204819353413949881892209413756185885429547183912309833597276037925483159208529398966959897249277095139518531258417599683 : Int) * 523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165) * (953246994765508927087625693161092742393867587664404223631251685761613669958148902765005077398859216701212773541378654471344814702573146379658424034115327350538240 : Int) = (-270917136032805969800607689449528945061486864769076530833803026771397601179803626220397019984235163465688133861587423813375105928270686424513919965254331454060867 : Int) * 523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165 * 2475966220170153057370456345872968162061993734193257723717536846134061480410776370818195006230803160262890320886697803821674843383306873713398503984715135975424 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) / ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2))))) = N3.frac (-270917136032805969800607689449528945061486864769076530833803026771397601179803626220397019984235163465688133861587423813375105928270686424513919965254331454060867) (953246994765508927087625693161092742393867587664404223631251685761613669958148902765005077398859216701212773541378654471344814702573146379658424034115327350538240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G016082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (953246994765508927087625693161092742393867587664404223631251685761613669958148902765005077398859216701212773541378654471344814702573146379658424034115327350538240 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (90908717609930889805567330661877893676172980085792944300770920349274985309424295689106471767316743536111142496240487525114518614060701978650896457110913024000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-270917136032805969800607689449528945061486864769076530833803026771397601179803626220397019984235163465688133861587423813375105928270686424513919965254331454060867 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 953246994765508927087625693161092742393867587664404223631251685761613669958148902765005077398859216701212773541378654471344814702573146379658424034115327350538240) * (90908717609930889805567330661877893676172980085792944300770920349274985309424295689106471767316743536111142496240487525114518614060701978650896457110913024000000000000000000000 : Int) = (37176449848761318942051310367411044738412483156154184609829009479777713288872492168158822717645230551857629806249679981747814628711388736820638398444175824574936091930635225133 : Int) * 953246994765508927087625693161092742393867587664404223631251685761613669958148902765005077398859216701212773541378654471344814702573146379658424034115327350538240 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) / ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2))))) + ((q11EdgeS005G016082P08LogK : Rat) * L2.lo)) = N3.frac (37176449848761318942051310367411044738412483156154184609829009479777713288872492168158822717645230551857629806249679981747814628711388736820638398444175824574936091930635225133) (90908717609930889805567330661877893676172980085792944300770920349274985309424295689106471767316743536111142496240487525114518614060701978650896457110913024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2475966220170153057370456345872968162061993734193257723717536846134061480410776370818195006230803160262890320886697803821674843383306873713398503984715135975424 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-148879635259223992051079276703066073039741981780292493782113947869668467864572326470633880715628246534287640754464197479873935596255487752 : Int) * 2475966220170153057370456345872968162061993734193257723717536846134061480410776370818195006230803160262890320886697803821674843383306873713398503984715135975424 + (44617416072567100887570413220204819353413949881892209413756185885429547183912309833597276037925483159208529398966959897249277095139518531258417599683 : Int) * 523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165) * (317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080 : Int) = (-90305711999483519808243673922033242293976384622315929808248675174268446016007624962928180470788420305495170609665618725390182269129581020418830232061783300768319 : Int) * 523846763552282478028895572651058106994687104564621567161124797013837390471547337192411082911850929088248727646689569743288228337563938165 * 2475966220170153057370456345872968162061993734193257723717536846134061480410776370818195006230803160262890320886697803821674843383306873713398503984715135975424 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) / ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2))))) = N3.frac (-90305711999483519808243673922033242293976384622315929808248675174268446016007624962928180470788420305495170609665618725390182269129581020418830232061783300768319) (317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (827506392653 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-90305711999483519808243673922033242293976384622315929808248675174268446016007624962928180470788420305495170609665618725390182269129581020418830232061783300768319 : Int) * 827506392653 + (1 : Int) * 317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080) * (317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080 : Int) = (-90305711999099536069777967591701433009276994911068936748432912921541269727453117007465818387501842801837469201023699854664867240698778408158714168022932527120959 : Int) * 317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080 * 827506392653 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) / ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2))))) + ((q11EdgeS005G016082P08LogUp - q11EdgeS005G016082P08LogDown) / q11EdgeS005G016082P08LogDown)) = N3.frac (-90305711999099536069777967591701433009276994911068936748432912921541269727453117007465818387501842801837469201023699854664867240698778408158714168022932527120959) (317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G016082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (30302905869976963268522443553959297892057660028597648100256973449758328436474765229702157255772247845370380832080162508371506204686900659550298819036971008000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-90305711999099536069777967591701433009276994911068936748432912921541269727453117007465818387501842801837469201023699854664867240698778408158714168022932527120959 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080) * (30302905869976963268522443553959297892057660028597648100256973449758328436474765229702157255772247845370380832080162508371506204686900659550298819036971008000000000000000000000 : Int) = (12392149950715854940478991885737552370611813389730647918232561430521397626145780892720357112613151444574591053425338358290789340364852314488522198001801430809419323582861993969 : Int) * 317748998255169642362541897720364247464622529221468074543750561920537889986049634255001692466286405567070924513792884823781604900857715459886141344705109116846080 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) / ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2))))) + ((q11EdgeS005G016082P08LogUp - q11EdgeS005G016082P08LogDown) / q11EdgeS005G016082P08LogDown)) + ((q11EdgeS005G016082P08LogK : Rat) * L2.hi)) = N3.frac (12392149950715854940478991885737552370611813389730647918232561430521397626145780892720357112613151444574591053425338358290789340364852314488522198001801430809419323582861993969) (30302905869976963268522443553959297892057660028597648100256973449758328436474765229702157255772247845370380832080162508371506204686900659550298819036971008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (90908717609930889805567330661877893676172980085792944300770920349274985309424295689106471767316743536111142496240487525114518614060701978650896457110913024000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (449637174110 : Int) * 90908717609930889805567330661877893676172980085792944300770920349274985309424295689106471767316743536111142496240487525114518614060701978650896457110913024000000000000000000000 ≤ (37176449848761318942051310367411044738412483156154184609829009479777713288872492168158822717645230551857629806249679981747814628711388736820638398444175824574936091930635225133 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (37176449848761318942051310367411044738412483156154184609829009479777713288872492168158822717645230551857629806249679981747814628711388736820638398444175824574936091930635225133 : Int) * 1099511627776 < ((449637174110 : Int)+1) * 90908717609930889805567330661877893676172980085792944300770920349274985309424295689106471767316743536111142496240487525114518614060701978650896457110913024000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) / ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2))))) + ((q11EdgeS005G016082P08LogK : Rat) * L2.lo))) = N3.frac (449637174110) 1099511627776 := root129_rdn_cert (449637174110 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30302905869976963268522443553959297892057660028597648100256973449758328436474765229702157255772247845370380832080162508371506204686900659550298819036971008000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((449637174152 : Int)-1) * 30302905869976963268522443553959297892057660028597648100256973449758328436474765229702157255772247845370380832080162508371506204686900659550298819036971008000000000000000000000 < (12392149950715854940478991885737552370611813389730647918232561430521397626145780892720357112613151444574591053425338358290789340364852314488522198001801430809419323582861993969 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (12392149950715854940478991885737552370611813389730647918232561430521397626145780892720357112613151444574591053425338358290789340364852314488522198001801430809419323582861993969 : Int) * 1099511627776 ≤ (449637174152 : Int) * 30302905869976963268522443553959297892057660028597648100256973449758328436474765229702157255772247845370380832080162508371506204686900659550298819036971008000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) / ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2))))) + ((q11EdgeS005G016082P08LogUp - q11EdgeS005G016082P08LogDown) / q11EdgeS005G016082P08LogDown)) + ((q11EdgeS005G016082P08LogK : Rat) * L2.hi))) = N3.frac (449637174152) 1099511627776 := root129_rup_cert (449637174152 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G016082P08LogPositive.lo = N3.frac (224818587055) (549755813888) := by simp only [q11EdgeS005G016082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G016082P08LogPositive.hi = N3.frac (56204646769) (137438953472) := by simp only [q11EdgeS005G016082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (449637174110 : Int) * 549755813888 = (224818587055 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) / ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2))))) + ((q11EdgeS005G016082P08LogK : Rat) * L2.lo))) = q11EdgeS005G016082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (449637174152 : Int) * 137438953472 = (56204646769 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G016082P08LogY * q11EdgeS005G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082P08LogY) * q11EdgeS005G016082P08LogP6) / ((1 : Rat) - (q11EdgeS005G016082P08LogY ^ 2))))) + ((q11EdgeS005G016082P08LogUp - q11EdgeS005G016082P08LogDown) / q11EdgeS005G016082P08LogDown)) + ((q11EdgeS005G016082P08LogK : Rat) * L2.hi))) = q11EdgeS005G016082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G016082P08LogValue : QI := ⟨((224818587055 : Rat) / 549755813888), ((56204646769 : Rat) / 137438953472)⟩
theorem q11EdgeS005G016082P08LogValue_exact : logI q11EdgeS005G016082P08LogArgument = q11EdgeS005G016082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082P08LogArgument q11EdgeS005G016082P08LogK q11EdgeS005G016082P08LogPositive q11EdgeS005G016082P08LogValue q11EdgeS005G016082P08LogK_exact q11EdgeS005G016082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P08LogArgument = N3.frac (42551996353909471232982350301444880723441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (42551996353909471232982350301444880723441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P08LogPositive.lo = N3.frac (224818587055) (549755813888) := by simp only [q11EdgeS005G016082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082P08LogPositive.hi = N3.frac (56204646769) (137438953472) := by simp only [q11EdgeS005G016082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082P08LogValue.lo = N3.frac (224818587055) (549755813888) := by simp only [q11EdgeS005G016082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082P08LogValue.hi = N3.frac (56204646769) (137438953472) := by simp only [q11EdgeS005G016082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (224818587055 : Int) * 549755813888 = (224818587055 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082P08LogPositive.lo = q11EdgeS005G016082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (56204646769 : Int) * 137438953472 = (56204646769 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082P08LogPositive.hi = q11EdgeS005G016082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082P08AtanMagnitude : Rat := ((107593211656727106521 : Rat) / 175999139655000000000)
def q11EdgeS005G016082P08AtanReduced : Rat := ((107593211656727106521 : Rat) / 175999139655000000000)
def q11EdgeS005G016082P08AtanRatio : Rat := ((39187283658454213042 : Rat) / 459591490966727106521)
def q11EdgeS005G016082P08AtanDown : Rat := ((46875186867 : Rat) / 549755813888)
def q11EdgeS005G016082P08AtanUp : Rat := ((93750373735 : Rat) / 1099511627776)
def q11EdgeS005G016082P08AtanIndex : Nat := 2
theorem q11EdgeS005G016082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082P08AtanArgument = q11EdgeS005G016082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082P08AtanArgument = N3.frac (-107593211656727106521) (175999139655000000000) := by simp only [q11EdgeS005G016082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-107593211656727106521 : Int) * 1 < (0 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G016082P08AtanArgument) = N3.frac (107593211656727106521) (175999139655000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-107593211656727106521) (175999139655000000000))
  have hBridge8 : q11EdgeS005G016082P08AtanMagnitude = N3.frac (107593211656727106521) (175999139655000000000) := by simp only [q11EdgeS005G016082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (107593211656727106521 : Int) * 175999139655000000000 = (107593211656727106521 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G016082P08AtanArgument) = q11EdgeS005G016082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G016082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082P08AtanMagnitude = q11EdgeS005G016082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G016082P08AtanMagnitude = N3.frac (107593211656727106521) (175999139655000000000) := by simp only [q11EdgeS005G016082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (107593211656727106521 : Int) * 1 ≤ (1 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P08AtanReduced = N3.frac (107593211656727106521) (175999139655000000000) := by simp only [q11EdgeS005G016082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (107593211656727106521 : Int) * 175999139655000000000 = (107593211656727106521 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P08AtanMagnitude = q11EdgeS005G016082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P08AtanIndex_exact : atIdx q11EdgeS005G016082P08AtanReduced = q11EdgeS005G016082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G016082P08AtanReduced = N3.frac (107593211656727106521) (175999139655000000000) := by simp only [q11EdgeS005G016082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 175999139655000000000 ≤ (107593211656727106521 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 175999139655000000000 ≤ (107593211656727106521 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (107593211656727106521 : Int) * 8 < (5 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G016082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G016082P08AtanIndex]
theorem q11EdgeS005G016082P08AtanRatio_exact : (q11EdgeS005G016082P08AtanReduced - (q11EdgeS005G016082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082P08AtanReduced * ((q11EdgeS005G016082P08AtanIndex : Rat) / 4)) = q11EdgeS005G016082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G016082P08AtanReduced = N3.frac (107593211656727106521) (175999139655000000000) := by simp only [q11EdgeS005G016082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G016082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G016082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G016082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((107593211656727106521 : Int) * 2 - (1 : Int) * 175999139655000000000) * (175999139655000000000 : Int) = (19593641829227106521 : Int) * 175999139655000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082P08AtanReduced - ((q11EdgeS005G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (19593641829227106521) (175999139655000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (107593211656727106521 : Int) * (1 : Int) * (351998279310000000000 : Int) = (107593211656727106521 : Int) * 175999139655000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P08AtanReduced * ((q11EdgeS005G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (107593211656727106521) (351998279310000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 351998279310000000000 + (107593211656727106521 : Int) * 1) * (351998279310000000000 : Int) = (459591490966727106521 : Int) * 1 * 351998279310000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082P08AtanReduced * ((q11EdgeS005G016082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (459591490966727106521) (351998279310000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (175999139655000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (459591490966727106521 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (459591490966727106521 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (19593641829227106521 : Int) * 351998279310000000000 * (459591490966727106521 : Int) = (39187283658454213042 : Int) * 175999139655000000000 * (459591490966727106521 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082P08AtanReduced - ((q11EdgeS005G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P08AtanReduced * ((q11EdgeS005G016082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (39187283658454213042) (459591490966727106521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082P08AtanRatio = N3.frac (39187283658454213042) (459591490966727106521) := by simp only [q11EdgeS005G016082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (459591490966727106521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (459591490966727106521 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (39187283658454213042 : Int) * 459591490966727106521 = (39187283658454213042 : Int) * 459591490966727106521 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082P08AtanReduced - ((q11EdgeS005G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P08AtanReduced * ((q11EdgeS005G016082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082P08AtanDown_exact : rdn q11EdgeS005G016082P08AtanRatio = q11EdgeS005G016082P08AtanDown := by
  have hBridge1 : q11EdgeS005G016082P08AtanRatio = N3.frac (39187283658454213042) (459591490966727106521) := by simp only [q11EdgeS005G016082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (459591490966727106521 : Nat) := by decide +kernel
  have hInt3 : (93750373734 : Int) * 459591490966727106521 ≤ (39187283658454213042 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (39187283658454213042 : Int) * 1099511627776 < ((93750373734 : Int)+1) * 459591490966727106521 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082P08AtanRatio) = N3.frac (93750373734) 1099511627776 := root129_rdn_cert (93750373734 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (93750373734 : Int) * 549755813888 = (46875186867 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082P08AtanRatio) = q11EdgeS005G016082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082P08AtanUp_exact : rup q11EdgeS005G016082P08AtanRatio = q11EdgeS005G016082P08AtanUp := by
  have hBridge1 : q11EdgeS005G016082P08AtanRatio = N3.frac (39187283658454213042) (459591490966727106521) := by simp only [q11EdgeS005G016082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (459591490966727106521 : Nat) := by decide +kernel
  have hInt3 : ((93750373735 : Int)-1) * 459591490966727106521 < (39187283658454213042 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (39187283658454213042 : Int) * 1099511627776 ≤ (93750373735 : Int) * 459591490966727106521 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082P08AtanRatio) = N3.frac (93750373735) 1099511627776 := root129_rup_cert (93750373735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P08AtanUp = N3.frac (93750373735) (1099511627776) := by simp only [q11EdgeS005G016082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (93750373735 : Int) * 1099511627776 = (93750373735 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082P08AtanRatio) = q11EdgeS005G016082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082P08AtanH0 : Rat := ((968522847546273852589385166043239542359612002989656595141979463370539286148635569510422209111651450145303909931855236613 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G016082P08AtanH1 : Rat := ((3198384067359098105946482102831420716448283261426544094091497430685389270594882646245967596085129 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G016082P08AtanH2 : Rat := ((2114760967510422161082550966793963958931072223117811029511605648157603893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G016082P08AtanH3 : Rat := ((999134529563372791123788286904717545686401608695 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G016082P08AtanH4 : Rat := ((3304770455645884706960783 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G016082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P08AtanP1 : Rat := ((2197283143816169275689 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G016082P08AtanP2 : Rat := ((4828053214098668432278051107632706886424721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G016082P08AtanP3 : Rat := ((10608599944786482779729657445045571597770165550717809925393907769 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G016082P08AtanP4 : Rat := ((23310097838168482679170507443252909186734891645460621763969095896561558798837999927841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G016082P08AtanP5 : Rat := ((51218885060513334653646528474422381669012726783481667233407712236335431326166894739728640940218423235557449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G016082P08AtanP6 : Rat := ((112542392788523765482612571776110556730832499423257306416099295618595172345777083989386150324696241162116323337400777980478557361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G016082P08AtanH6_exact : hsum (-q11EdgeS005G016082P08AtanDown ^ 2) 6 0 = q11EdgeS005G016082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge8 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (-2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082P08AtanH5_exact : hsum (-q11EdgeS005G016082P08AtanDown ^ 2) 5 1 = q11EdgeS005G016082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge8 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (-2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2197283143816169275689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH6)) = q11EdgeS005G016082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P08AtanDown ^ 2) 5 0 q11EdgeS005G016082P08AtanH6 q11EdgeS005G016082P08AtanH5 q11EdgeS005G016082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f35d7e531a378b81 : q11EdgeS005G016082P08AtanH4 = N3.frac (3304770455645884706960783) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanH4_exact : hsum (-q11EdgeS005G016082P08AtanDown ^ 2) 4 2 = q11EdgeS005G016082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge8 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (-2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P08AtanH4 = N3.frac (3304770455645884706960783) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f35d7e531a378b81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2197283143816169275689 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2197283143816169275689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH5) = N3.frac (-2197283143816169275689) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2197283143816169275689 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304770455645884706960783 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH5)) = N3.frac (3304770455645884706960783) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304770455645884706960783 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304770455645884706960783 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH5)) = q11EdgeS005G016082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P08AtanDown ^ 2) 4 1 q11EdgeS005G016082P08AtanH5 q11EdgeS005G016082P08AtanH4 q11EdgeS005G016082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_adec9bbb8cea0c5c : q11EdgeS005G016082P08AtanH3 = N3.frac (999134529563372791123788286904717545686401608695) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanH3_exact : hsum (-q11EdgeS005G016082P08AtanDown ^ 2) 3 3 = q11EdgeS005G016082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge8 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (-2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P08AtanH3 = N3.frac (999134529563372791123788286904717545686401608695) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_adec9bbb8cea0c5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P08AtanH4 = N3.frac (3304770455645884706960783) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f35d7e531a378b81
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2197283143816169275689 : Int) * (3304770455645884706960783 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-806835157374709305892147941103861475293144943 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH4) = N3.frac (-806835157374709305892147941103861475293144943) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-806835157374709305892147941103861475293144943 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999134529563372791123788286904717545686401608695 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH4)) = N3.frac (999134529563372791123788286904717545686401608695) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999134529563372791123788286904717545686401608695 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999134529563372791123788286904717545686401608695 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH4)) = q11EdgeS005G016082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P08AtanDown ^ 2) 3 2 q11EdgeS005G016082P08AtanH4 q11EdgeS005G016082P08AtanH3 q11EdgeS005G016082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb595d6c90a6ffb8 : q11EdgeS005G016082P08AtanH2 = N3.frac (2114760967510422161082550966793963958931072223117811029511605648157603893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanH2_exact : hsum (-q11EdgeS005G016082P08AtanDown ^ 2) 2 4 = q11EdgeS005G016082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge8 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (-2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P08AtanH2 = N3.frac (2114760967510422161082550966793963958931072223117811029511605648157603893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb595d6c90a6ffb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P08AtanH3 = N3.frac (999134529563372791123788286904717545686401608695) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_adec9bbb8cea0c5c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2197283143816169275689 : Int) * (999134529563372791123788286904717545686401608695 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2195381460214297089470767757471976084773868062133605895690362554515855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH3) = N3.frac (-2195381460214297089470767757471976084773868062133605895690362554515855) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2195381460214297089470767757471976084773868062133605895690362554515855 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2114760967510422161082550966793963958931072223117811029511605648157603893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH3)) = N3.frac (2114760967510422161082550966793963958931072223117811029511605648157603893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2114760967510422161082550966793963958931072223117811029511605648157603893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2114760967510422161082550966793963958931072223117811029511605648157603893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH3)) = q11EdgeS005G016082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P08AtanDown ^ 2) 2 3 q11EdgeS005G016082P08AtanH3 q11EdgeS005G016082P08AtanH2 q11EdgeS005G016082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_55a0bb45d94c3e5d : q11EdgeS005G016082P08AtanH1 = N3.frac (3198384067359098105946482102831420716448283261426544094091497430685389270594882646245967596085129) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanH1_exact : hsum (-q11EdgeS005G016082P08AtanDown ^ 2) 1 5 = q11EdgeS005G016082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge8 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (-2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P08AtanH1 = N3.frac (3198384067359098105946482102831420716448283261426544094091497430685389270594882646245967596085129) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55a0bb45d94c3e5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P08AtanH2 = N3.frac (2114760967510422161082550966793963958931072223117811029511605648157603893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb595d6c90a6ffb8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2197283143816169275689 : Int) * (2114760967510422161082550966793963958931072223117811029511605648157603893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-4646728627111024218468669987544089467813445549630245237223537442831954626636268645667576657277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH2) = N3.frac (-4646728627111024218468669987544089467813445549630245237223537442831954626636268645667576657277) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-4646728627111024218468669987544089467813445549630245237223537442831954626636268645667576657277 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3198384067359098105946482102831420716448283261426544094091497430685389270594882646245967596085129 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH2)) = N3.frac (3198384067359098105946482102831420716448283261426544094091497430685389270594882646245967596085129) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3198384067359098105946482102831420716448283261426544094091497430685389270594882646245967596085129 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3198384067359098105946482102831420716448283261426544094091497430685389270594882646245967596085129 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH2)) = q11EdgeS005G016082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P08AtanDown ^ 2) 1 4 q11EdgeS005G016082P08AtanH2 q11EdgeS005G016082P08AtanH1 q11EdgeS005G016082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f571a143f23517d : q11EdgeS005G016082P08AtanH0 = N3.frac (968522847546273852589385166043239542359612002989656595141979463370539286148635569510422209111651450145303909931855236613) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanH0_exact : hsum (-q11EdgeS005G016082P08AtanDown ^ 2) 0 6 = q11EdgeS005G016082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge8 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (-2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P08AtanH0 = N3.frac (968522847546273852589385166043239542359612002989656595141979463370539286148635569510422209111651450145303909931855236613) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f571a143f23517d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P08AtanH1 = N3.frac (3198384067359098105946482102831420716448283261426544094091497430685389270594882646245967596085129) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55a0bb45d94c3e5d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2197283143816169275689 : Int) * (3198384067359098105946482102831420716448283261426544094091497430685389270594882646245967596085129 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2342585132886115201170382024299101797552772634612010756266486110075298301055699954825311408712871244171403749304709627 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH1) = N3.frac (-2342585132886115201170382024299101797552772634612010756266486110075298301055699954825311408712871244171403749304709627) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2342585132886115201170382024299101797552772634612010756266486110075298301055699954825311408712871244171403749304709627 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968522847546273852589385166043239542359612002989656595141979463370539286148635569510422209111651450145303909931855236613 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH1)) = N3.frac (968522847546273852589385166043239542359612002989656595141979463370539286148635569510422209111651450145303909931855236613) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968522847546273852589385166043239542359612002989656595141979463370539286148635569510422209111651450145303909931855236613 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968522847546273852589385166043239542359612002989656595141979463370539286148635569510422209111651450145303909931855236613 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P08AtanDown ^ 2)) * q11EdgeS005G016082P08AtanH1)) = q11EdgeS005G016082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P08AtanDown ^ 2) 0 5 q11EdgeS005G016082P08AtanH1 q11EdgeS005G016082P08AtanH0 q11EdgeS005G016082P08AtanH1_exact hBridge33
theorem q11EdgeS005G016082P08AtanP0_exact : (q11EdgeS005G016082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G016082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7a322990fdf70bad : q11EdgeS005G016082P08AtanP1 = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanP1_exact : (q11EdgeS005G016082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G016082P08AtanP1 = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7a322990fdf70bad
  have hBridge2 : q11EdgeS005G016082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge10 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2197283143816169275689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P08AtanP0 * (q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2197283143816169275689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2197283143816169275689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P08AtanP0 * (q11EdgeS005G016082P08AtanDown ^ 2)) = q11EdgeS005G016082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08AtanDown ^ 2) 0 q11EdgeS005G016082P08AtanP0 q11EdgeS005G016082P08AtanP1 q11EdgeS005G016082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1490af2dfe97c778 : q11EdgeS005G016082P08AtanP2 = N3.frac (4828053214098668432278051107632706886424721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanP2_exact : (q11EdgeS005G016082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G016082P08AtanP2 = N3.frac (4828053214098668432278051107632706886424721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1490af2dfe97c778
  have hBridge2 : q11EdgeS005G016082P08AtanP1 = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7a322990fdf70bad
  have hBridge3 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge10 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2197283143816169275689 : Int) * (2197283143816169275689 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4828053214098668432278051107632706886424721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P08AtanP1 * (q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (4828053214098668432278051107632706886424721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4828053214098668432278051107632706886424721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4828053214098668432278051107632706886424721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P08AtanP1 * (q11EdgeS005G016082P08AtanDown ^ 2)) = q11EdgeS005G016082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08AtanDown ^ 2) 1 q11EdgeS005G016082P08AtanP1 q11EdgeS005G016082P08AtanP2 q11EdgeS005G016082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba9346ec7c6062f9 : q11EdgeS005G016082P08AtanP3 = N3.frac (10608599944786482779729657445045571597770165550717809925393907769) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanP3_exact : (q11EdgeS005G016082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G016082P08AtanP3 = N3.frac (10608599944786482779729657445045571597770165550717809925393907769) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba9346ec7c6062f9
  have hBridge2 : q11EdgeS005G016082P08AtanP2 = N3.frac (4828053214098668432278051107632706886424721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1490af2dfe97c778
  have hBridge3 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge10 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4828053214098668432278051107632706886424721 : Int) * (2197283143816169275689 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10608599944786482779729657445045571597770165550717809925393907769 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P08AtanP2 * (q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (10608599944786482779729657445045571597770165550717809925393907769) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10608599944786482779729657445045571597770165550717809925393907769 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10608599944786482779729657445045571597770165550717809925393907769 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P08AtanP2 * (q11EdgeS005G016082P08AtanDown ^ 2)) = q11EdgeS005G016082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08AtanDown ^ 2) 2 q11EdgeS005G016082P08AtanP2 q11EdgeS005G016082P08AtanP3 q11EdgeS005G016082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c5f98ff06ae44c5 : q11EdgeS005G016082P08AtanP4 = N3.frac (23310097838168482679170507443252909186734891645460621763969095896561558798837999927841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanP4_exact : (q11EdgeS005G016082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G016082P08AtanP4 = N3.frac (23310097838168482679170507443252909186734891645460621763969095896561558798837999927841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7c5f98ff06ae44c5
  have hBridge2 : q11EdgeS005G016082P08AtanP3 = N3.frac (10608599944786482779729657445045571597770165550717809925393907769) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba9346ec7c6062f9
  have hBridge3 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge10 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10608599944786482779729657445045571597770165550717809925393907769 : Int) * (2197283143816169275689 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (23310097838168482679170507443252909186734891645460621763969095896561558798837999927841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P08AtanP3 * (q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (23310097838168482679170507443252909186734891645460621763969095896561558798837999927841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23310097838168482679170507443252909186734891645460621763969095896561558798837999927841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (23310097838168482679170507443252909186734891645460621763969095896561558798837999927841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P08AtanP3 * (q11EdgeS005G016082P08AtanDown ^ 2)) = q11EdgeS005G016082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08AtanDown ^ 2) 3 q11EdgeS005G016082P08AtanP3 q11EdgeS005G016082P08AtanP4 q11EdgeS005G016082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51ee6d40ed68b437 : q11EdgeS005G016082P08AtanP5 = N3.frac (51218885060513334653646528474422381669012726783481667233407712236335431326166894739728640940218423235557449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanP5_exact : (q11EdgeS005G016082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G016082P08AtanP5 = N3.frac (51218885060513334653646528474422381669012726783481667233407712236335431326166894739728640940218423235557449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51ee6d40ed68b437
  have hBridge2 : q11EdgeS005G016082P08AtanP4 = N3.frac (23310097838168482679170507443252909186734891645460621763969095896561558798837999927841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7c5f98ff06ae44c5
  have hBridge3 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge10 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23310097838168482679170507443252909186734891645460621763969095896561558798837999927841 : Int) * (2197283143816169275689 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (51218885060513334653646528474422381669012726783481667233407712236335431326166894739728640940218423235557449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P08AtanP4 * (q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (51218885060513334653646528474422381669012726783481667233407712236335431326166894739728640940218423235557449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51218885060513334653646528474422381669012726783481667233407712236335431326166894739728640940218423235557449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (51218885060513334653646528474422381669012726783481667233407712236335431326166894739728640940218423235557449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P08AtanP4 * (q11EdgeS005G016082P08AtanDown ^ 2)) = q11EdgeS005G016082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08AtanDown ^ 2) 4 q11EdgeS005G016082P08AtanP4 q11EdgeS005G016082P08AtanP5 q11EdgeS005G016082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2d500cfb8a3d2abe : q11EdgeS005G016082P08AtanP6 = N3.frac (112542392788523765482612571776110556730832499423257306416099295618595172345777083989386150324696241162116323337400777980478557361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanP6_exact : (q11EdgeS005G016082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G016082P08AtanP6 = N3.frac (112542392788523765482612571776110556730832499423257306416099295618595172345777083989386150324696241162116323337400777980478557361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2d500cfb8a3d2abe
  have hBridge2 : q11EdgeS005G016082P08AtanP5 = N3.frac (51218885060513334653646528474422381669012726783481667233407712236335431326166894739728640940218423235557449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51ee6d40ed68b437
  have hBridge3 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46875186867 : Int) * (46875186867 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2197283143816169275689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P08AtanDown ^ 2) = (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanDown) := pow_two q11EdgeS005G016082P08AtanDown
  have hBridge10 : (q11EdgeS005G016082P08AtanDown ^ 2) = N3.frac (2197283143816169275689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51218885060513334653646528474422381669012726783481667233407712236335431326166894739728640940218423235557449 : Int) * (2197283143816169275689 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (112542392788523765482612571776110556730832499423257306416099295618595172345777083989386150324696241162116323337400777980478557361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P08AtanP5 * (q11EdgeS005G016082P08AtanDown ^ 2)) = N3.frac (112542392788523765482612571776110556730832499423257306416099295618595172345777083989386150324696241162116323337400777980478557361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112542392788523765482612571776110556730832499423257306416099295618595172345777083989386150324696241162116323337400777980478557361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (112542392788523765482612571776110556730832499423257306416099295618595172345777083989386150324696241162116323337400777980478557361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P08AtanP5 * (q11EdgeS005G016082P08AtanDown ^ 2)) = q11EdgeS005G016082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P08AtanDown ^ 2) 5 q11EdgeS005G016082P08AtanP5 q11EdgeS005G016082P08AtanP6 q11EdgeS005G016082P08AtanP5_exact hBridge19
def q11EdgeS005G016082P08AtanSeries : QI := ⟨((178375784584208590205858564258014625918298721398131961484968885977099626413179317256863413887945153230104538224906245048390551643874557302278672604637545917 : Rat) / (5005 * 2 ^ 507)), ((178375784586119921768564621911737859261182455782248078170221434425192220244642450924109905652015240907179250429123858717255897957775712038983956783167060547 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G016082P08AtanShifted : QI := ⟨((109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621 : Rat) / (477313995361328125 * 2 ^ 507)), ((21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G016082P08AtanPositive : QI := ⟨((109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621 : Rat) / (477313995361328125 * 2 ^ 507)), ((21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G016082P08AtanValue : QI := ⟨((-603310102297 : Rat) / 1099511627776), ((-603310102295 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c2650858b9b3ffe9 : q11EdgeS005G016082P08AtanSeries.lo = N3.frac (178375784584208590205858564258014625918298721398131961484968885977099626413179317256863413887945153230104538224906245048390551643874557302278672604637545917) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02bac9488e1e36e9 : q11EdgeS005G016082P08AtanSeries.hi = N3.frac (178375784586119921768564621911737859261182455782248078170221434425192220244642450924109905652015240907179250429123858717255897957775712038983956783167060547) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanSeries_exact : atser q11EdgeS005G016082P08AtanRatio = q11EdgeS005G016082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082P08AtanRatio q11EdgeS005G016082P08AtanDown q11EdgeS005G016082P08AtanUp q11EdgeS005G016082P08AtanH0 q11EdgeS005G016082P08AtanP6 q11EdgeS005G016082P08AtanSeries
    q11EdgeS005G016082P08AtanDown_exact q11EdgeS005G016082P08AtanUp_exact q11EdgeS005G016082P08AtanH0_exact q11EdgeS005G016082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P08AtanDown = N3.frac (46875186867) (549755813888) := by simp only [q11EdgeS005G016082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P08AtanUp = N3.frac (93750373735) (1099511627776) := by simp only [q11EdgeS005G016082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P08AtanH0 = N3.frac (968522847546273852589385166043239542359612002989656595141979463370539286148635569510422209111651450145303909931855236613) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f571a143f23517d
  have hBridge7 : q11EdgeS005G016082P08AtanP6 = N3.frac (112542392788523765482612571776110556730832499423257306416099295618595172345777083989386150324696241162116323337400777980478557361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2d500cfb8a3d2abe
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (46875186867 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G016082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (46875186867 : Int) * (968522847546273852589385166043239542359612002989656595141979463370539286148635569510422209111651450145303909931855236613 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (45399689463690539269683441478914676550150374753756315565439251741770410700782077057884008756175611792532655080561451452226875161471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanH0) = N3.frac (45399689463690539269683441478914676550150374753756315565439251741770410700782077057884008756175611792532655080561451452226875161471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46875186867 : Int) * (112542392788523765482612571776110556730832499423257306416099295618595172345777083989386150324696241162116323337400777980478557361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5275445692421364720067948741368632433209178030941855964077732539348723063732371550328829641091889029486699897631654557906111254383453377987 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanP6) = N3.frac (5275445692421364720067948741368632433209178030941855964077732539348723063732371550328829641091889029486699897631654557906111254383453377987) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5275445692421364720067948741368632433209178030941855964077732539348723063732371550328829641091889029486699897631654557906111254383453377987 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5275445692421364720067948741368632433209178030941855964077732539348723063732371550328829641091889029486699897631654557906111254383453377987 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanP6) / (13 : Rat)) = N3.frac (5275445692421364720067948741368632433209178030941855964077732539348723063732371550328829641091889029486699897631654557906111254383453377987) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((45399689463690539269683441478914676550150374753756315565439251741770410700782077057884008756175611792532655080561451452226875161471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5275445692421364720067948741368632433209178030941855964077732539348723063732371550328829641091889029486699897631654557906111254383453377987 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (178375784584208590205858564258014625918298721398131961484968885977099626413179317256863413887945153230104538224906245048390551643874557302278672604637545917 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanH0) - ((q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanP6) / (13 : Rat))) = N3.frac (178375784584208590205858564258014625918298721398131961484968885977099626413179317256863413887945153230104538224906245048390551643874557302278672604637545917) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((45399689463690539269683441478914676550150374753756315565439251741770410700782077057884008756175611792532655080561451452226875161471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5275445692421364720067948741368632433209178030941855964077732539348723063732371550328829641091889029486699897631654557906111254383453377987 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (178375784584212652299041728708849078238829575245105532552052711206191966267234615773622487814038906428928178979458949807311728017884145007944547863738595907 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanH0) + ((q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanP6) / (13 : Rat))) = N3.frac (178375784584212652299041728708849078238829575245105532552052711206191966267234615773622487814038906428928178979458949807311728017884145007944547863738595907) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((93750373735 : Int) * 549755813888 - (46875186867 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082P08AtanUp - q11EdgeS005G016082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((178375784584212652299041728708849078238829575245105532552052711206191966267234615773622487814038906428928178979458949807311728017884145007944547863738595907 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (178375784586119921768564621911737859261182455782248078170221434425192220244642450924109905652015240907179250429123858717255897957775712038983956783167060547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanH0) + ((q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P08AtanUp - q11EdgeS005G016082P08AtanDown)) = N3.frac (178375784586119921768564621911737859261182455782248078170221434425192220244642450924109905652015240907179250429123858717255897957775712038983956783167060547) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G016082P08AtanSeries.lo = N3.frac (178375784584208590205858564258014625918298721398131961484968885977099626413179317256863413887945153230104538224906245048390551643874557302278672604637545917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2650858b9b3ffe9
  have hBridge52 : q11EdgeS005G016082P08AtanSeries.hi = N3.frac (178375784586119921768564621911737859261182455782248078170221434425192220244642450924109905652015240907179250429123858717255897957775712038983956783167060547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02bac9488e1e36e9
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (178375784584208590205858564258014625918298721398131961484968885977099626413179317256863413887945153230104538224906245048390551643874557302278672604637545917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (178375784584208590205858564258014625918298721398131961484968885977099626413179317256863413887945153230104538224906245048390551643874557302278672604637545917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanH0) - ((q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanP6) / (13 : Rat))) = q11EdgeS005G016082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (178375784586119921768564621911737859261182455782248078170221434425192220244642450924109905652015240907179250429123858717255897957775712038983956783167060547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (178375784586119921768564621911737859261182455782248078170221434425192220244642450924109905652015240907179250429123858717255897957775712038983956783167060547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanH0) + ((q11EdgeS005G016082P08AtanDown * q11EdgeS005G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P08AtanUp - q11EdgeS005G016082P08AtanDown)) = q11EdgeS005G016082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_05a6cedac3219052 : q11EdgeS005G016082P08AtanShifted.lo = N3.frac (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7120bab0a51b38e0 : q11EdgeS005G016082P08AtanShifted.hi = N3.frac (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanShifted_exact : atanS q11EdgeS005G016082P08AtanReduced = q11EdgeS005G016082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082P08AtanReduced q11EdgeS005G016082P08AtanRatio q11EdgeS005G016082P08AtanIndex q11EdgeS005G016082P08AtanSeries q11EdgeS005G016082P08AtanShifted
    q11EdgeS005G016082P08AtanIndex_exact q11EdgeS005G016082P08AtanRatio_exact q11EdgeS005G016082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P08AtanSeries.lo = N3.frac (178375784584208590205858564258014625918298721398131961484968885977099626413179317256863413887945153230104538224906245048390551643874557302278672604637545917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2650858b9b3ffe9
  have hBridge9 : q11EdgeS005G016082P08AtanSeries.hi = N3.frac (178375784586119921768564621911737859261182455782248078170221434425192220244642450924109905652015240907179250429123858717255897957775712038983956783167060547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02bac9488e1e36e9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (178375784584208590205858564258014625918298721398131961484968885977099626413179317256863413887945153230104538224906245048390551643874557302278672604637545917 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G016082P08AtanSeries.lo) = N3.frac (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (178375784586119921768564621911737859261182455782248078170221434425192220244642450924109905652015240907179250429123858717255897957775712038983956783167060547 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G016082P08AtanSeries.hi) = N3.frac (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082P08AtanShifted.lo = N3.frac (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05a6cedac3219052
  have hBridge21 : q11EdgeS005G016082P08AtanShifted.hi = N3.frac (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7120bab0a51b38e0
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G016082P08AtanSeries.lo) = q11EdgeS005G016082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G016082P08AtanSeries.hi) = q11EdgeS005G016082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f35c41dd7887145a : q11EdgeS005G016082P08AtanPositive.lo = N3.frac (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e34b9234ede781f : q11EdgeS005G016082P08AtanPositive.hi = N3.frac (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P08AtanPositive_exact : atanP q11EdgeS005G016082P08AtanMagnitude = q11EdgeS005G016082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082P08AtanMagnitude q11EdgeS005G016082P08AtanReduced q11EdgeS005G016082P08AtanShifted q11EdgeS005G016082P08AtanPositive
    q11EdgeS005G016082P08AtanReduced_exact q11EdgeS005G016082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P08AtanMagnitude = N3.frac (107593211656727106521) (175999139655000000000) := by simp only [q11EdgeS005G016082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (107593211656727106521 : Int) * 1 ≤ (1 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P08AtanShifted.lo = N3.frac (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05a6cedac3219052
  have hBridge10 : q11EdgeS005G016082P08AtanShifted.hi = N3.frac (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7120bab0a51b38e0
  have hBridge11 : q11EdgeS005G016082P08AtanPositive.lo = N3.frac (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f35c41dd7887145a
  have hBridge12 : q11EdgeS005G016082P08AtanPositive.hi = N3.frac (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e34b9234ede781f
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G016082P08AtanShifted.lo = q11EdgeS005G016082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G016082P08AtanShifted.hi = q11EdgeS005G016082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G016082P08AtanValue_exact : atanI q11EdgeS005G016082P08AtanArgument = q11EdgeS005G016082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082P08AtanArgument q11EdgeS005G016082P08AtanMagnitude q11EdgeS005G016082P08AtanPositive q11EdgeS005G016082P08AtanValue
    q11EdgeS005G016082P08AtanMagnitude_exact q11EdgeS005G016082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P08AtanArgument = N3.frac (-107593211656727106521) (175999139655000000000) := by simp only [q11EdgeS005G016082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (175999139655000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-107593211656727106521 : Int) * 1 < (0 : Int) * 175999139655000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P08AtanPositive.lo = N3.frac (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f35c41dd7887145a
  have hBridge10 : q11EdgeS005G016082P08AtanPositive.hi = N3.frac (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e34b9234ede781f
  have hBridge11 : (-q11EdgeS005G016082P08AtanPositive.hi) = N3.frac (-21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt13 : (-603310102297 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (-21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4489362952316663361354981355838801602014660652537073613420620073819677252223614425252567720444274284526624317920188055301547922133672161788753453314543090195969288962048 rfl
  have hInt14 : (-21947382712661505747051314308110285656693951908557281105373237953515080724881058623983244087147783698974178684674487815510179985680562246408630704630009294984999593825527 : Int) * 1099511627776 < ((-603310102297 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35508976873172081900891147630055079640280977629800668748307586218468285762926278512224890316887635643550006185152170722533247900649912780183681313738256909804030711037951 rfl
  have hBridge15 : (rdn (-q11EdgeS005G016082P08AtanPositive.hi)) = N3.frac (-603310102297) 1099511627776 := root129_rdn_cert (-603310102297 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G016082P08AtanPositive.lo) = N3.frac (-109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-603310102295 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22872756323639500175897264814790314750664416322108831943366394723410709536665661489624892684780994616886528423686839478347398260943533897264950232601086725200843955503103 rfl
  have hInt19 : (-109736913563125249952907640932491944023817718657672522526861553192976173539204248136118803851781362878118733317079210841533435256388514240637987934603000705404649955448621 : Int) * 1099511627776 ≤ (-603310102295 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 177118942803804226135333380114679091460813775089579879865274636738029105539083803197762397501878555023496624091674954410826580852974390812597223602662913274799156044496896 rfl
  have hBridge20 : (rup (-q11EdgeS005G016082P08AtanPositive.lo)) = N3.frac (-603310102295) 1099511627776 := root129_rup_cert (-603310102295 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G016082P08AtanValue.lo = N3.frac (-603310102297) (1099511627776) := by simp only [q11EdgeS005G016082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G016082P08AtanValue.hi = N3.frac (-603310102295) (1099511627776) := by simp only [q11EdgeS005G016082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-603310102297 : Int) * 1099511627776 = (-603310102297 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G016082P08AtanPositive.hi)) = q11EdgeS005G016082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-603310102295 : Int) * 1099511627776 = (-603310102295 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G016082P08AtanPositive.lo)) = q11EdgeS005G016082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G016082P08 : EV := ⟨⟨((-35896736281 : Rat) / 549755813888), ((-35896736273 : Rat) / 549755813888)⟩, ⟨((224818587055 : Rat) / 1099511627776), ((56204646769 : Rat) / 274877906944)⟩, ⟨((-603310102297 : Rat) / 1099511627776), ((-603310102295 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G016082P08AtU_exact : edge q11EdgeS005G016082P08U q11EdgeS005G016082Y = q11EdgeS005G016082P08 := by
  refine q11Edge082_exact q11EdgeS005G016082P08U q11EdgeS005G016082Y q11EdgeS005G016082P08LogArgument q11EdgeS005G016082P08AtanArgument q11EdgeS005G016082P08LogValue q11EdgeS005G016082P08AtanValue q11EdgeS005G016082P08
    q11EdgeS005G016082P08LogArgument_exact q11EdgeS005G016082P08AtanArgument_exact q11EdgeS005G016082P08LogValue_exact q11EdgeS005G016082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P08U = N3.frac (-107593211656727106521) (168135417552297605000) := by simp only [q11EdgeS005G016082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-107593211656727106521 : Int) * 1 < (0 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G016082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082P08LogValue.lo = N3.frac (224818587055) (549755813888) := by simp only [q11EdgeS005G016082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082P08LogValue.hi = N3.frac (56204646769) (137438953472) := by simp only [q11EdgeS005G016082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (224818587055 : Int) * (1099511627776 : Int) = (224818587055 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.lo) = N3.frac (224818587055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (56204646769 : Int) * (274877906944 : Int) = (56204646769 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.hi) = N3.frac (56204646769) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082P08AtanValue.lo = N3.frac (-603310102297) (1099511627776) := by simp only [q11EdgeS005G016082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082P08AtanValue.hi = N3.frac (-603310102295) (1099511627776) := by simp only [q11EdgeS005G016082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((56204646769 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-218673260175 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.hi) - (1 : Rat)) = N3.frac (-218673260175) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-107593211656727106521 : Int) * (-218673260175 : Int) * (1848668466397241812823362764800 : Int) = (941110334627013174129662884047 : Int) * 168135417552297605000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.hi) - (1 : Rat))) = N3.frac (941110334627013174129662884047) (1848668466397241812823362764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (-603310102297 : Int) * (577708895749138066507300864 : Int) = (-331818934217006372773546875 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082P08AtanValue.lo) = N3.frac (-331818934217006372773546875) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1848668466397241812823362764800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((941110334627013174129662884047 : Int) * 577708895749138066507300864 + (-331818934217006372773546875 : Int) * 1848668466397241812823362764800) * (1848668466397241812823362764800 : Int) = (-120710254867407218745687115953 : Int) * 1848668466397241812823362764800 * 577708895749138066507300864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P08AtanValue.lo)) = N3.frac (-120710254867407218745687115953) (1848668466397241812823362764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((224818587055 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-874693040721 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.lo) - (1 : Rat)) = N3.frac (-874693040721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-107593211656727106521 : Int) * (-874693040721 : Int) * (184866846639724181282336276480000 : Int) = (94111033464960774857757557641641 : Int) * 168135417552297605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.lo) - (1 : Rat))) = N3.frac (94111033464960774857757557641641) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (-603310102295 : Int) * (577708895749138066507300864 : Int) = (-331818934215906378150703125 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082P08AtanValue.hi) = N3.frac (-331818934215906378150703125) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((94111033464960774857757557641641 : Int) * 577708895749138066507300864 + (-331818934215906378150703125 : Int) * 184866846639724181282336276480000) * (184866846639724181282336276480000 : Int) = (-12071025484129266150467442358359 : Int) * 184866846639724181282336276480000 * 577708895749138066507300864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P08AtanValue.hi)) = N3.frac (-12071025484129266150467442358359) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1848668466397241812823362764800 : Nat) := by decide +kernel
  have hInt79 : (-71793472562 : Int) * 1848668466397241812823362764800 ≤ (-120710254867407218745687115953 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-120710254867407218745687115953 : Int) * 1099511627776 < ((-71793472562 : Int)+1) * 1848668466397241812823362764800 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P08AtanValue.lo))) = N3.frac (-71793472562) 1099511627776 := root129_rdn_cert (-71793472562 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (184866846639724181282336276480000 : Nat) := by decide +kernel
  have hInt83 : ((-71793472546 : Int)-1) * 184866846639724181282336276480000 < (-12071025484129266150467442358359 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-12071025484129266150467442358359 : Int) * 1099511627776 ≤ (-71793472546 : Int) * 184866846639724181282336276480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P08AtanValue.hi))) = N3.frac (-71793472546) 1099511627776 := root129_rup_cert (-71793472546 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082P08.g.lo = N3.frac (-35896736281) (549755813888) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-71793472562 : Int) * 549755813888 = (-35896736281 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P08AtanValue.lo))) = q11EdgeS005G016082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082P08.g.hi = N3.frac (-35896736273) (549755813888) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-71793472546 : Int) * 549755813888 = (-35896736273 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P08AtanValue.hi))) = q11EdgeS005G016082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082P08.l.lo = N3.frac (224818587055) (1099511627776) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (224818587055 : Int) * 1099511627776 = (224818587055 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.lo) = q11EdgeS005G016082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082P08.l.hi = N3.frac (56204646769) (274877906944) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (56204646769 : Int) * 274877906944 = (56204646769 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P08LogValue.hi) = q11EdgeS005G016082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082P08.a.lo = N3.frac (-603310102297) (1099511627776) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-603310102297 : Int) * 1099511627776 = (-603310102297 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082P08AtanValue.lo = q11EdgeS005G016082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082P08.a.hi = N3.frac (-603310102295) (1099511627776) := by simp only [q11EdgeS005G016082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-603310102295 : Int) * 1099511627776 = (-603310102295 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082P08AtanValue.hi = q11EdgeS005G016082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082P08_exact : edge (q11EdgeS005G016082X - pinnedEdge 8) q11EdgeS005G016082Y = q11EdgeS005G016082P08 := by
  rw [q11EdgeS005G016082P08U_exact]
  exact q11EdgeS005G016082P08AtU_exact

end Li2Lean.P0.Q11Data
end
