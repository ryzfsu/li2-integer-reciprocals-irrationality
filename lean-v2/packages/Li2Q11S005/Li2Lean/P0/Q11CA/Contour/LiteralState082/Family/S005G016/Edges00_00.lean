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

def q11EdgeS005G016082P00U : Rat := ((60542205895570498479 : Rat) / 168135417552297605000)
def q11EdgeS005G016082P00LogArgument : Rat := ((34641055854001844742807130135924541313441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082P00AtanArgument : Rat := ((20180735298523499493 : Rat) / 58666379885000000000)
theorem q11EdgeS005G016082P00U_exact : q11EdgeS005G016082X - pinnedEdge 0 = q11EdgeS005G016082P00U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 32 - (8 : Int) * 168135417552297605000) * (168135417552297605000 : Int) = (60542205895570498479 : Int) * 168135417552297605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X - pinnedEdge 0) = N3.frac (60542205895570498479) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082P00U = N3.frac (60542205895570498479) (168135417552297605000) := by simp only [q11EdgeS005G016082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (60542205895570498479 : Int) * 168135417552297605000 = (60542205895570498479 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X - pinnedEdge 0) = q11EdgeS005G016082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082P00LogArgument_exact : q11EdgeS005G016082P00U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082P00LogArgument := by
  have hBridge1 : q11EdgeS005G016082P00U = N3.frac (60542205895570498479) (168135417552297605000) := by simp only [q11EdgeS005G016082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60542205895570498479 : Int) * (60542205895570498479 : Int) * (28269518635485465554585214488736025000000 : Int) = (3665358694701651223782130135924541313441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P00U * q11EdgeS005G016082P00U) = N3.frac (3665358694701651223782130135924541313441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00U ^ 2) = (q11EdgeS005G016082P00U * q11EdgeS005G016082P00U) := pow_two q11EdgeS005G016082P00U
  have hBridge8 : (q11EdgeS005G016082P00U ^ 2) = N3.frac (3665358694701651223782130135924541313441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3665358694701651223782130135924541313441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (34641055854001844742807130135924541313441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082P00U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (34641055854001844742807130135924541313441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082P00LogArgument = N3.frac (34641055854001844742807130135924541313441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34641055854001844742807130135924541313441 : Int) * 28269518635485465554585214488736025000000 = (34641055854001844742807130135924541313441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082P00U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082P00AtanArgument_exact : q11EdgeS005G016082P00U / q11EdgeS005G016082Y = q11EdgeS005G016082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G016082P00U = N3.frac (60542205895570498479) (168135417552297605000) := by simp only [q11EdgeS005G016082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60542205895570498479 : Int) * 33627083510459521 * (58666379885000000000 : Int) = (20180735298523499493 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P00U / q11EdgeS005G016082Y) = N3.frac (20180735298523499493) (58666379885000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082P00AtanArgument = N3.frac (20180735298523499493) (58666379885000000000) := by simp only [q11EdgeS005G016082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20180735298523499493 : Int) * 58666379885000000000 = (20180735298523499493 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P00U / q11EdgeS005G016082Y) = q11EdgeS005G016082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082P00LogK : Int := 0
def q11EdgeS005G016082P00LogDown : Rat := ((1347325513427 : Rat) / 1099511627776)
def q11EdgeS005G016082P00LogUp : Rat := ((336831378357 : Rat) / 274877906944)
def q11EdgeS005G016082P00LogY : Rat := ((247813885651 : Rat) / 2446837141203)
theorem q11EdgeS005G016082P00LogK_exact : logRed q11EdgeS005G016082P00LogArgument = q11EdgeS005G016082P00LogK := by
  have hBridge1 : q11EdgeS005G016082P00LogArgument = N3.frac (34641055854001844742807130135924541313441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (10980848820965992282072703891144345296161 : Int) * 34641055854001844742807130135924541313441 + (-13455772000799083571058195011582294543723 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082P00LogArgument.num = (34641055854001844742807130135924541313441 : Int) ∧ q11EdgeS005G016082P00LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (10980848820965992282072703891144345296161) (-13455772000799083571058195011582294543723) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 34641055854001844742807130135924541313441 := by decide +kernel
  have hInt6 : (34641055854001844742807130135924541313441 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 34641055854001844742807130135924541313441 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (34641055854001844742807130135924541313441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (34641055854001844742807130135924541313441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P00LogArgument / pow2z (0 : Int)) = N3.frac (34641055854001844742807130135924541313441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (34641055854001844742807130135924541313441 : Int) * 3 ≤ (4 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G016082P00LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 28269518635485465554585214488736025000000 ≤ (34641055854001844742807130135924541313441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G016082P00LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082P00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34641055854001844742807130135924541313441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G016082P00LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G016082P00LogDown_exact : rdn (q11EdgeS005G016082P00LogArgument / pow2z q11EdgeS005G016082P00LogK) = q11EdgeS005G016082P00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P00LogArgument = N3.frac (34641055854001844742807130135924541313441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34641055854001844742807130135924541313441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (34641055854001844742807130135924541313441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P00LogArgument / pow2z q11EdgeS005G016082P00LogK) = N3.frac (34641055854001844742807130135924541313441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28269518635485465554585214488736025000000 : Nat) := by decide +kernel
  have hInt17 : (1347325513427 : Int) * 28269518635485465554585214488736025000000 ≤ (34641055854001844742807130135924541313441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (34641055854001844742807130135924541313441 : Int) * 1099511627776 < ((1347325513427 : Int)+1) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082P00LogArgument / pow2z q11EdgeS005G016082P00LogK)) = N3.frac (1347325513427) 1099511627776 := root129_rdn_cert (1347325513427 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P00LogDown = N3.frac (1347325513427) (1099511627776) := by simp only [q11EdgeS005G016082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1347325513427 : Int) * 1099511627776 = (1347325513427 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082P00LogArgument / pow2z q11EdgeS005G016082P00LogK)) = q11EdgeS005G016082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P00LogUp_exact : rup (q11EdgeS005G016082P00LogArgument / pow2z q11EdgeS005G016082P00LogK) = q11EdgeS005G016082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P00LogArgument = N3.frac (34641055854001844742807130135924541313441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34641055854001844742807130135924541313441 : Int) * 1 * (28269518635485465554585214488736025000000 : Int) = (34641055854001844742807130135924541313441 : Int) * 28269518635485465554585214488736025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P00LogArgument / pow2z q11EdgeS005G016082P00LogK) = N3.frac (34641055854001844742807130135924541313441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (28269518635485465554585214488736025000000 : Nat) := by decide +kernel
  have hInt17 : ((1347325513428 : Int)-1) * 28269518635485465554585214488736025000000 < (34641055854001844742807130135924541313441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (34641055854001844742807130135924541313441 : Int) * 1099511627776 ≤ (1347325513428 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082P00LogArgument / pow2z q11EdgeS005G016082P00LogK)) = N3.frac (1347325513428) 1099511627776 := root129_rup_cert (1347325513428 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P00LogUp = N3.frac (336831378357) (274877906944) := by simp only [q11EdgeS005G016082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1347325513428 : Int) * 274877906944 = (336831378357 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082P00LogArgument / pow2z q11EdgeS005G016082P00LogK)) = q11EdgeS005G016082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P00LogY_exact : logCoordinate q11EdgeS005G016082P00LogDown = q11EdgeS005G016082P00LogY := by
  have hBridge1 : q11EdgeS005G016082P00LogDown = N3.frac (1347325513427) (1099511627776) := by simp only [q11EdgeS005G016082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1347325513427 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (247813885651 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082P00LogDown - (1 : Rat)) = N3.frac (247813885651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1347325513427 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2446837141203 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P00LogDown + (1 : Rat)) = N3.frac (2446837141203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (247813885651 : Int) * 1099511627776 * (2446837141203 : Int) = (247813885651 : Int) * 1099511627776 * (2446837141203 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082P00LogDown - (1 : Rat)) / (q11EdgeS005G016082P00LogDown + (1 : Rat))) = N3.frac (247813885651) (2446837141203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082P00LogDown = ((q11EdgeS005G016082P00LogDown - (1 : Rat)) / (q11EdgeS005G016082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082P00LogDown = N3.frac (247813885651) (2446837141203) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (247813885651 : Int) * 2446837141203 = (247813885651 : Int) * 2446837141203 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082P00LogDown = q11EdgeS005G016082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082P00LogH0 : Rat := ((424526589830252471949131609615299202255521220844218754612824630679168992962839980556986824422897795054771967663768723719043124 : Rat) / 423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695)
def q11EdgeS005G016082P00LogH1 : Rat := ((23700976484311091036701322699018007496525498590504499383711074415379719834341723713405715648071135229 : Rat) / 70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855)
def q11EdgeS005G016082P00LogH2 : Rat := ((2378038392093565131405535579246917634506183466572166439164715437502407715744 : Rat) / 11803018134564249183736452959213888196054440872908606957829448065411380868095)
def q11EdgeS005G016082P00LogH3 : Rat := ((56779926161381664882526490719049298315073723043425 : Rat) / 394287438986151684826314281639006612685503859106491)
def q11EdgeS005G016082P00LogH4 : Rat := ((7378870827618687721822612 : Rat) / 65857131951275167363159299)
def q11EdgeS005G016082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P00LogP1 : Rat := ((61411721921446903693801 : Rat) / 5987011995570469760287209)
def q11EdgeS005G016082P00LogP2 : Rat := ((3771399589357122180979549209934974977965827601 : Rat) / 35844312635104698620574025603546055698682169009681)
def q11EdgeS005G016082P00LogP3 : Rat := ((231608142836258630946420383938068963605290298397911978461038858401401 : Rat) / 214600329719349985158844599258434330837353470416520126505989964825661470329)
def q11EdgeS005G016082P00LogP4 : Rat := ((14223454862603069814265647267655668596749241040349962296823196280602035025994703308853415201 : Rat) / 1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761)
def q11EdgeS005G016082P00LogP5 : Rat := ((873486854784431500151340155662420578211074136547436179257216293922915029868709019959399125637953989320380822869001 : Rat) / 7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049)
def q11EdgeS005G016082P00LogP6 : Rat := ((53642331828060780189256751182026919704932470598773656914305781256510616362247521908616844119015674219831882190279608718423081441238762801 : Rat) / 46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241)
theorem q11EdgeS005G016082P00LogH6_exact : hsum (q11EdgeS005G016082P00LogY ^ 2) 6 0 = q11EdgeS005G016082P00LogH6 := by
  have hBridge1 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge8 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082P00LogH5_exact : hsum (q11EdgeS005G016082P00LogY ^ 2) 5 1 = q11EdgeS005G016082P00LogH5 := by
  have hBridge1 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge8 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61411721921446903693801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5987011995570469760287209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH6)) = q11EdgeS005G016082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 5 0 q11EdgeS005G016082P00LogH6 q11EdgeS005G016082P00LogH5 q11EdgeS005G016082P00LogH6_exact hBridge32
theorem q11EdgeS005G016082P00LogH4_exact : hsum (q11EdgeS005G016082P00LogY ^ 2) 4 2 = q11EdgeS005G016082P00LogH4 := by
  have hBridge1 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge8 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P00LogH4 = N3.frac (7378870827618687721822612) (65857131951275167363159299) := by simp only [q11EdgeS005G016082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65857131951275167363159299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61411721921446903693801 : Int) * (1 : Int) * (65857131951275167363159299 : Int) = (61411721921446903693801 : Int) * 5987011995570469760287209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH5) = N3.frac (61411721921446903693801) (65857131951275167363159299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65857131951275167363159299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (65857131951275167363159299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65857131951275167363159299 + (61411721921446903693801 : Int) * 9) * (65857131951275167363159299 : Int) = (7378870827618687721822612 : Int) * 9 * 65857131951275167363159299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH5)) = N3.frac (7378870827618687721822612) (65857131951275167363159299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65857131951275167363159299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65857131951275167363159299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7378870827618687721822612 : Int) * 65857131951275167363159299 = (7378870827618687721822612 : Int) * 65857131951275167363159299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH5)) = q11EdgeS005G016082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 4 1 q11EdgeS005G016082P00LogH5 q11EdgeS005G016082P00LogH4 q11EdgeS005G016082P00LogH5_exact hBridge32
theorem q11EdgeS005G016082P00LogH3_exact : hsum (q11EdgeS005G016082P00LogY ^ 2) 3 3 = q11EdgeS005G016082P00LogH3 := by
  have hBridge1 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge8 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P00LogH3 = N3.frac (56779926161381664882526490719049298315073723043425) (394287438986151684826314281639006612685503859106491) := by simp only [q11EdgeS005G016082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P00LogH4 = N3.frac (7378870827618687721822612) (65857131951275167363159299) := by simp only [q11EdgeS005G016082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (65857131951275167363159299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (394287438986151684826314281639006612685503859106491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61411721921446903693801 : Int) * (7378870827618687721822612 : Int) * (394287438986151684826314281639006612685503859106491 : Int) = (453149163359995621624450484905496502858886028212 : Int) * 5987011995570469760287209 * 65857131951275167363159299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH4) = N3.frac (453149163359995621624450484905496502858886028212) (394287438986151684826314281639006612685503859106491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (394287438986151684826314281639006612685503859106491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (394287438986151684826314281639006612685503859106491 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 394287438986151684826314281639006612685503859106491 + (453149163359995621624450484905496502858886028212 : Int) * 7) * (394287438986151684826314281639006612685503859106491 : Int) = (56779926161381664882526490719049298315073723043425 : Int) * 7 * 394287438986151684826314281639006612685503859106491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH4)) = N3.frac (56779926161381664882526490719049298315073723043425) (394287438986151684826314281639006612685503859106491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (394287438986151684826314281639006612685503859106491 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (394287438986151684826314281639006612685503859106491 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56779926161381664882526490719049298315073723043425 : Int) * 394287438986151684826314281639006612685503859106491 = (56779926161381664882526490719049298315073723043425 : Int) * 394287438986151684826314281639006612685503859106491 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH4)) = q11EdgeS005G016082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 3 2 q11EdgeS005G016082P00LogH4 q11EdgeS005G016082P00LogH3 q11EdgeS005G016082P00LogH4_exact hBridge32
theorem q11EdgeS005G016082P00LogH2_exact : hsum (q11EdgeS005G016082P00LogY ^ 2) 2 4 = q11EdgeS005G016082P00LogH2 := by
  have hBridge1 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge8 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P00LogH2 = N3.frac (2378038392093565131405535579246917634506183466572166439164715437502407715744) (11803018134564249183736452959213888196054440872908606957829448065411380868095) := by simp only [q11EdgeS005G016082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P00LogH3 = N3.frac (56779926161381664882526490719049298315073723043425) (394287438986151684826314281639006612685503859106491) := by simp only [q11EdgeS005G016082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (394287438986151684826314281639006612685503859106491 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2360603626912849836747290591842777639210888174581721391565889613082276173619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61411721921446903693801 : Int) * (56779926161381664882526490719049298315073723043425 : Int) * (2360603626912849836747290591842777639210888174581721391565889613082276173619 : Int) = (3486953036143058931648997480827999059059058398089009519765164884026308425 : Int) * 5987011995570469760287209 * 394287438986151684826314281639006612685503859106491 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH3) = N3.frac (3486953036143058931648997480827999059059058398089009519765164884026308425) (2360603626912849836747290591842777639210888174581721391565889613082276173619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2360603626912849836747290591842777639210888174581721391565889613082276173619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11803018134564249183736452959213888196054440872908606957829448065411380868095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2360603626912849836747290591842777639210888174581721391565889613082276173619 + (3486953036143058931648997480827999059059058398089009519765164884026308425 : Int) * 5) * (11803018134564249183736452959213888196054440872908606957829448065411380868095 : Int) = (2378038392093565131405535579246917634506183466572166439164715437502407715744 : Int) * 5 * 2360603626912849836747290591842777639210888174581721391565889613082276173619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH3)) = N3.frac (2378038392093565131405535579246917634506183466572166439164715437502407715744) (11803018134564249183736452959213888196054440872908606957829448065411380868095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11803018134564249183736452959213888196054440872908606957829448065411380868095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11803018134564249183736452959213888196054440872908606957829448065411380868095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2378038392093565131405535579246917634506183466572166439164715437502407715744 : Int) * 11803018134564249183736452959213888196054440872908606957829448065411380868095 = (2378038392093565131405535579246917634506183466572166439164715437502407715744 : Int) * 11803018134564249183736452959213888196054440872908606957829448065411380868095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH3)) = q11EdgeS005G016082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 2 3 q11EdgeS005G016082P00LogH3 q11EdgeS005G016082P00LogH2 q11EdgeS005G016082P00LogH3_exact hBridge32
theorem q11EdgeS005G016082P00LogH1_exact : hsum (q11EdgeS005G016082P00LogY ^ 2) 1 5 = q11EdgeS005G016082P00LogH1 := by
  have hBridge1 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge8 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P00LogH1 = N3.frac (23700976484311091036701322699018007496525498590504499383711074415379719834341723713405715648071135229) (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855) := by simp only [q11EdgeS005G016082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P00LogH2 = N3.frac (2378038392093565131405535579246917634506183466572166439164715437502407715744) (11803018134564249183736452959213888196054440872908606957829448065411380868095) := by simp only [q11EdgeS005G016082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11803018134564249183736452959213888196054440872908606957829448065411380868095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61411721921446903693801 : Int) * (2378038392093565131405535579246917634506183466572166439164715437502407715744 : Int) * (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 : Int) = (146039432453774741004805779883611474167949028852842103088298364152391393889320215394221116422902944 : Int) * 5987011995570469760287209 * 11803018134564249183736452959213888196054440872908606957829448065411380868095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH2) = N3.frac (146039432453774741004805779883611474167949028852842103088298364152391393889320215394221116422902944) (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 + (146039432453774741004805779883611474167949028852842103088298364152391393889320215394221116422902944 : Int) * 3) * (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 : Int) = (23700976484311091036701322699018007496525498590504499383711074415379719834341723713405715648071135229 : Int) * 3 * 70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH2)) = N3.frac (23700976484311091036701322699018007496525498590504499383711074415379719834341723713405715648071135229) (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23700976484311091036701322699018007496525498590504499383711074415379719834341723713405715648071135229 : Int) * 70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 = (23700976484311091036701322699018007496525498590504499383711074415379719834341723713405715648071135229 : Int) * 70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH2)) = q11EdgeS005G016082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 1 4 q11EdgeS005G016082P00LogH2 q11EdgeS005G016082P00LogH1 q11EdgeS005G016082P00LogH2_exact hBridge32
theorem q11EdgeS005G016082P00LogH0_exact : hsum (q11EdgeS005G016082P00LogY ^ 2) 0 6 = q11EdgeS005G016082P00LogH0 := by
  have hBridge1 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge8 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P00LogH0 = N3.frac (424526589830252471949131609615299202255521220844218754612824630679168992962839980556986824422897795054771967663768723719043124) (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695) := by simp only [q11EdgeS005G016082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P00LogH1 = N3.frac (23700976484311091036701322699018007496525498590504499383711074415379719834341723713405715648071135229) (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855) := by simp only [q11EdgeS005G016082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61411721921446903693801 : Int) * (23700976484311091036701322699018007496525498590504499383711074415379719834341723713405715648071135229 : Int) * (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 : Int) = (1455517777121264995939546500034073259720690927631552121245260058884127807297065706173475129370157265335003511803647480015429 : Int) * 5987011995570469760287209 * 70664811155571948887089550757403188067072648684954971841868328153681985321357210494034483594944696855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH1) = N3.frac (1455517777121264995939546500034073259720690927631552121245260058884127807297065706173475129370157265335003511803647480015429) (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 + (1455517777121264995939546500034073259720690927631552121245260058884127807297065706173475129370157265335003511803647480015429 : Int) * 1) * (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 : Int) = (424526589830252471949131609615299202255521220844218754612824630679168992962839980556986824422897795054771967663768723719043124 : Int) * 1 * 423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH1)) = N3.frac (424526589830252471949131609615299202255521220844218754612824630679168992962839980556986824422897795054771967663768723719043124) (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (424526589830252471949131609615299202255521220844218754612824630679168992962839980556986824422897795054771967663768723719043124 : Int) * 423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 = (424526589830252471949131609615299202255521220844218754612824630679168992962839980556986824422897795054771967663768723719043124 : Int) * 423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P00LogY ^ 2) * q11EdgeS005G016082P00LogH1)) = q11EdgeS005G016082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 0 5 q11EdgeS005G016082P00LogH1 q11EdgeS005G016082P00LogH0 q11EdgeS005G016082P00LogH1_exact hBridge32
theorem q11EdgeS005G016082P00LogP0_exact : (q11EdgeS005G016082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P00LogP0 := by
  have hBridge1 : q11EdgeS005G016082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082P00LogP1_exact : (q11EdgeS005G016082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P00LogP1 := by
  have hBridge1 : q11EdgeS005G016082P00LogP1 = N3.frac (61411721921446903693801) (5987011995570469760287209) := by simp only [q11EdgeS005G016082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge10 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (61411721921446903693801 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 1 * 5987011995570469760287209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P00LogP0 * (q11EdgeS005G016082P00LogY ^ 2)) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61411721921446903693801 : Int) * 5987011995570469760287209 = (61411721921446903693801 : Int) * 5987011995570469760287209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P00LogP0 * (q11EdgeS005G016082P00LogY ^ 2)) = q11EdgeS005G016082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 0 q11EdgeS005G016082P00LogP0 q11EdgeS005G016082P00LogP1 q11EdgeS005G016082P00LogP0_exact hBridge19
theorem q11EdgeS005G016082P00LogP2_exact : (q11EdgeS005G016082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P00LogP2 := by
  have hBridge1 : q11EdgeS005G016082P00LogP2 = N3.frac (3771399589357122180979549209934974977965827601) (35844312635104698620574025603546055698682169009681) := by simp only [q11EdgeS005G016082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P00LogP1 = N3.frac (61411721921446903693801) (5987011995570469760287209) := by simp only [q11EdgeS005G016082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge10 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge9.trans hBridge8
  have hInt11 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35844312635104698620574025603546055698682169009681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61411721921446903693801 : Int) * (61411721921446903693801 : Int) * (35844312635104698620574025603546055698682169009681 : Int) = (3771399589357122180979549209934974977965827601 : Int) * 5987011995570469760287209 * 5987011995570469760287209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P00LogP1 * (q11EdgeS005G016082P00LogY ^ 2)) = N3.frac (3771399589357122180979549209934974977965827601) (35844312635104698620574025603546055698682169009681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35844312635104698620574025603546055698682169009681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (35844312635104698620574025603546055698682169009681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3771399589357122180979549209934974977965827601 : Int) * 35844312635104698620574025603546055698682169009681 = (3771399589357122180979549209934974977965827601 : Int) * 35844312635104698620574025603546055698682169009681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P00LogP1 * (q11EdgeS005G016082P00LogY ^ 2)) = q11EdgeS005G016082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 1 q11EdgeS005G016082P00LogP1 q11EdgeS005G016082P00LogP2 q11EdgeS005G016082P00LogP1_exact hBridge19
theorem q11EdgeS005G016082P00LogP3_exact : (q11EdgeS005G016082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P00LogP3 := by
  have hBridge1 : q11EdgeS005G016082P00LogP3 = N3.frac (231608142836258630946420383938068963605290298397911978461038858401401) (214600329719349985158844599258434330837353470416520126505989964825661470329) := by simp only [q11EdgeS005G016082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P00LogP2 = N3.frac (3771399589357122180979549209934974977965827601) (35844312635104698620574025603546055698682169009681) := by simp only [q11EdgeS005G016082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge10 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge9.trans hBridge8
  have hInt11 : (35844312635104698620574025603546055698682169009681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (214600329719349985158844599258434330837353470416520126505989964825661470329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3771399589357122180979549209934974977965827601 : Int) * (61411721921446903693801 : Int) * (214600329719349985158844599258434330837353470416520126505989964825661470329 : Int) = (231608142836258630946420383938068963605290298397911978461038858401401 : Int) * 35844312635104698620574025603546055698682169009681 * 5987011995570469760287209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P00LogP2 * (q11EdgeS005G016082P00LogY ^ 2)) = N3.frac (231608142836258630946420383938068963605290298397911978461038858401401) (214600329719349985158844599258434330837353470416520126505989964825661470329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214600329719349985158844599258434330837353470416520126505989964825661470329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (214600329719349985158844599258434330837353470416520126505989964825661470329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (231608142836258630946420383938068963605290298397911978461038858401401 : Int) * 214600329719349985158844599258434330837353470416520126505989964825661470329 = (231608142836258630946420383938068963605290298397911978461038858401401 : Int) * 214600329719349985158844599258434330837353470416520126505989964825661470329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P00LogP2 * (q11EdgeS005G016082P00LogY ^ 2)) = q11EdgeS005G016082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 2 q11EdgeS005G016082P00LogP2 q11EdgeS005G016082P00LogP3 q11EdgeS005G016082P00LogP2_exact hBridge19
theorem q11EdgeS005G016082P00LogP4_exact : (q11EdgeS005G016082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P00LogP4 := by
  have hBridge1 : q11EdgeS005G016082P00LogP4 = N3.frac (14223454862603069814265647267655668596749241040349962296823196280602035025994703308853415201) (1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761) := by simp only [q11EdgeS005G016082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P00LogP3 = N3.frac (231608142836258630946420383938068963605290298397911978461038858401401) (214600329719349985158844599258434330837353470416520126505989964825661470329) := by simp only [q11EdgeS005G016082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge10 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge9.trans hBridge8
  have hInt11 : (214600329719349985158844599258434330837353470416520126505989964825661470329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (231608142836258630946420383938068963605290298397911978461038858401401 : Int) * (61411721921446903693801 : Int) * (1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761 : Int) = (14223454862603069814265647267655668596749241040349962296823196280602035025994703308853415201 : Int) * 214600329719349985158844599258434330837353470416520126505989964825661470329 * 5987011995570469760287209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P00LogP3 * (q11EdgeS005G016082P00LogY ^ 2)) = N3.frac (14223454862603069814265647267655668596749241040349962296823196280602035025994703308853415201) (1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14223454862603069814265647267655668596749241040349962296823196280602035025994703308853415201 : Int) * 1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761 = (14223454862603069814265647267655668596749241040349962296823196280602035025994703308853415201 : Int) * 1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P00LogP3 * (q11EdgeS005G016082P00LogY ^ 2)) = q11EdgeS005G016082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 3 q11EdgeS005G016082P00LogP3 q11EdgeS005G016082P00LogP4 q11EdgeS005G016082P00LogP3_exact hBridge19
theorem q11EdgeS005G016082P00LogP5_exact : (q11EdgeS005G016082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P00LogP5 := by
  have hBridge1 : q11EdgeS005G016082P00LogP5 = N3.frac (873486854784431500151340155662420578211074136547436179257216293922915029868709019959399125637953989320380822869001) (7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049) := by simp only [q11EdgeS005G016082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P00LogP4 = N3.frac (14223454862603069814265647267655668596749241040349962296823196280602035025994703308853415201) (1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761) := by simp only [q11EdgeS005G016082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge10 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge9.trans hBridge8
  have hInt11 : (1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14223454862603069814265647267655668596749241040349962296823196280602035025994703308853415201 : Int) * (61411721921446903693801 : Int) * (7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049 : Int) = (873486854784431500151340155662420578211074136547436179257216293922915029868709019959399125637953989320380822869001 : Int) * 1284814748283126343401628195589148873946775430635544942579424148248763369479222008982445156271721761 * 5987011995570469760287209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P00LogP4 * (q11EdgeS005G016082P00LogY ^ 2)) = N3.frac (873486854784431500151340155662420578211074136547436179257216293922915029868709019959399125637953989320380822869001) (7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (873486854784431500151340155662420578211074136547436179257216293922915029868709019959399125637953989320380822869001 : Int) * 7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049 = (873486854784431500151340155662420578211074136547436179257216293922915029868709019959399125637953989320380822869001 : Int) * 7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P00LogP4 * (q11EdgeS005G016082P00LogY ^ 2)) = q11EdgeS005G016082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 4 q11EdgeS005G016082P00LogP4 q11EdgeS005G016082P00LogP5 q11EdgeS005G016082P00LogP4_exact hBridge19
theorem q11EdgeS005G016082P00LogP6_exact : (q11EdgeS005G016082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P00LogP6 := by
  have hBridge1 : q11EdgeS005G016082P00LogP6 = N3.frac (53642331828060780189256751182026919704932470598773656914305781256510616362247521908616844119015674219831882190279608718423081441238762801) (46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241) := by simp only [q11EdgeS005G016082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P00LogP5 = N3.frac (873486854784431500151340155662420578211074136547436179257216293922915029868709019959399125637953989320380822869001) (7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049) := by simp only [q11EdgeS005G016082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge10 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge9.trans hBridge8
  have hInt11 : (7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (873486854784431500151340155662420578211074136547436179257216293922915029868709019959399125637953989320380822869001 : Int) * (61411721921446903693801 : Int) * (46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241 : Int) = (53642331828060780189256751182026919704932470598773656914305781256510616362247521908616844119015674219831882190279608718423081441238762801 : Int) * 7692201310056931035512582965732093254469100543937949136210534011277906639191689360923879078064138868898853893672092295255049 * 5987011995570469760287209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P00LogP5 * (q11EdgeS005G016082P00LogY ^ 2)) = N3.frac (53642331828060780189256751182026919704932470598773656914305781256510616362247521908616844119015674219831882190279608718423081441238762801) (46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53642331828060780189256751182026919704932470598773656914305781256510616362247521908616844119015674219831882190279608718423081441238762801 : Int) * 46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241 = (53642331828060780189256751182026919704932470598773656914305781256510616362247521908616844119015674219831882190279608718423081441238762801 : Int) * 46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P00LogP5 * (q11EdgeS005G016082P00LogY ^ 2)) = q11EdgeS005G016082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00LogY ^ 2) 5 q11EdgeS005G016082P00LogP5 q11EdgeS005G016082P00LogP6 q11EdgeS005G016082P00LogP5_exact hBridge19
def q11EdgeS005G016082P00LogPositive : QI := ⟨((223481697521 : Rat) / 1099511627776), ((223481697523 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P00LogPositive_exact : logPos q11EdgeS005G016082P00LogArgument q11EdgeS005G016082P00LogK = q11EdgeS005G016082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082P00LogArgument q11EdgeS005G016082P00LogK q11EdgeS005G016082P00LogDown q11EdgeS005G016082P00LogUp q11EdgeS005G016082P00LogY q11EdgeS005G016082P00LogH0 q11EdgeS005G016082P00LogP6 q11EdgeS005G016082P00LogPositive
    q11EdgeS005G016082P00LogDown_exact q11EdgeS005G016082P00LogUp_exact q11EdgeS005G016082P00LogY_exact q11EdgeS005G016082P00LogH0_exact q11EdgeS005G016082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P00LogDown = N3.frac (1347325513427) (1099511627776) := by simp only [q11EdgeS005G016082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P00LogUp = N3.frac (336831378357) (274877906944) := by simp only [q11EdgeS005G016082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P00LogY = N3.frac (247813885651) (2446837141203) := by simp only [q11EdgeS005G016082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082P00LogH0 = N3.frac (424526589830252471949131609615299202255521220844218754612824630679168992962839980556986824422897795054771967663768723719043124) (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695) := by simp only [q11EdgeS005G016082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P00LogP6 = N3.frac (53642331828060780189256751182026919704932470598773656914305781256510616362247521908616844119015674219831882190279608718423081441238762801) (46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241) := by simp only [q11EdgeS005G016082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1347325513427 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2446837141203 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2446837141203 ≤ (247813885651 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G016082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (247813885651 : Int) * (424526589830252471949131609615299202255521220844218754612824630679168992962839980556986824422897795054771967663768723719043124 : Int) * (1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085 : Int) = (105203583788003165584062185793955328607901257105693144140052151805243891289798050633960196196649608249763293676509452115421164182073813724 : Int) * 2446837141203 * 423071072053131206953192063115265128995800529916587202491579370620284865155542914850813349293527637789436964151965076239027695 := by decide +kernel
  have hBridge21 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogH0) = N3.frac (105203583788003165584062185793955328607901257105693144140052151805243891289798050633960196196649608249763293676509452115421164182073813724) (1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (105203583788003165584062185793955328607901257105693144140052151805243891289798050633960196196649608249763293676509452115421164182073813724 : Int) * (1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085 : Int) = (210407167576006331168124371587910657215802514211386288280104303610487782579596101267920392393299216499526587353018904230842328364147627448 : Int) * 1 * 1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogH0)) = N3.frac (210407167576006331168124371587910657215802514211386288280104303610487782579596101267920392393299216499526587353018904230842328364147627448) (1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (112684928623521955947501708918677200979915072572444196735631576590909596592161339253871105354400798406007156143870069874071080561013539701540760523634250554733923 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (247813885651 : Int) * (53642331828060780189256751182026919704932470598773656914305781256510616362247521908616844119015674219831882190279608718423081441238762801 : Int) * (112684928623521955947501708918677200979915072572444196735631576590909596592161339253871105354400798406007156143870069874071080561013539701540760523634250554733923 : Int) = (13293314685692051974898318676102578166161893929641414515392878382349140982461536987620091880082242125790086689546054378664320161318203040555726468451 : Int) * 2446837141203 * 46053301515653728479930737669496272058184901217597081500431323167626397407678217264772354233955945373037027654446395073834814885632419897846147368241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) = N3.frac (13293314685692051974898318676102578166161893929641414515392878382349140982461536987620091880082242125790086689546054378664320161318203040555726468451) (112684928623521955947501708918677200979915072572444196735631576590909596592161339253871105354400798406007156143870069874071080561013539701540760523634250554733923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2446837141203 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (247813885651 : Int) * (247813885651 : Int) * (5987011995570469760287209 : Int) = (61411721921446903693801 : Int) * 2446837141203 * 2446837141203 := by decide +kernel
  have hBridge36 : (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) = N3.frac (61411721921446903693801) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G016082P00LogY ^ 2) = (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogY) := pow_two q11EdgeS005G016082P00LogY
  have hBridge38 : (q11EdgeS005G016082P00LogY ^ 2) = N3.frac (61411721921446903693801) (5987011995570469760287209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5987011995570469760287209 - (61411721921446903693801 : Int) * 1) * (5987011995570469760287209 : Int) = (5925600273649022856593408 : Int) * 1 * 5987011995570469760287209 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2)) = N3.frac (5925600273649022856593408) (5987011995570469760287209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (112684928623521955947501708918677200979915072572444196735631576590909596592161339253871105354400798406007156143870069874071080561013539701540760523634250554733923 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5987011995570469760287209 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (111529063977437104209778231052185808851563037923552840339325220642202822024147607727589079167875868771105232121050901158758828176572221584469662231412261179621376 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5925600273649022856593408 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (13293314685692051974898318676102578166161893929641414515392878382349140982461536987620091880082242125790086689546054378664320161318203040555726468451 : Int) * 5987011995570469760287209 * (111529063977437104209778231052185808851563037923552840339325220642202822024147607727589079167875868771105232121050901158758828176572221584469662231412261179621376 : Int) = (13293314685692051974898318676102578166161893929641414515392878382349140982461536987620091880082242125790086689546054378664320161318203040555726468451 : Int) * 112684928623521955947501708918677200979915072572444196735631576590909596592161339253871105354400798406007156143870069874071080561013539701540760523634250554733923 * (5925600273649022856593408 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) / ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2))) = N3.frac (13293314685692051974898318676102578166161893929641414515392878382349140982461536987620091880082242125790086689546054378664320161318203040555726468451) (111529063977437104209778231052185808851563037923552840339325220642202822024147607727589079167875868771105232121050901158758828176572221584469662231412261179621376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (111529063977437104209778231052185808851563037923552840339325220642202822024147607727589079167875868771105232121050901158758828176572221584469662231412261179621376 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (55764531988718552104889115526092904425781518961776420169662610321101411012073803863794539583937934385552616060525450579379414088286110792234831115706130589810688 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (13293314685692051974898318676102578166161893929641414515392878382349140982461536987620091880082242125790086689546054378664320161318203040555726468451 : Int) * (55764531988718552104889115526092904425781518961776420169662610321101411012073803863794539583937934385552616060525450579379414088286110792234831115706130589810688 : Int) = (13293314685692051974898318676102578166161893929641414515392878382349140982461536987620091880082242125790086689546054378664320161318203040555726468451 : Int) * 1 * 111529063977437104209778231052185808851563037923552840339325220642202822024147607727589079167875868771105232121050901158758828176572221584469662231412261179621376 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) / ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2)))) = N3.frac (13293314685692051974898318676102578166161893929641414515392878382349140982461536987620091880082242125790086689546054378664320161318203040555726468451) (55764531988718552104889115526092904425781518961776420169662610321101411012073803863794539583937934385552616060525450579379414088286110792234831115706130589810688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G016082P00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G016082P00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G016082P00LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G016082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((336831378357 : Int) * 1099511627776 - (1347325513427 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G016082P00LogUp - q11EdgeS005G016082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1347325513427 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1347325513427 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1347325513427 : Int) = (1 : Int) * 1099511627776 * (1347325513427 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G016082P00LogUp - q11EdgeS005G016082P00LogDown) / q11EdgeS005G016082P00LogDown) = N3.frac (1) (1347325513427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (55764531988718552104889115526092904425781518961776420169662610321101411012073803863794539583937934385552616060525450579379414088286110792234831115706130589810688 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((210407167576006331168124371587910657215802514211386288280104303610487782579596101267920392393299216499526587353018904230842328364147627448 : Int) * 55764531988718552104889115526092904425781518961776420169662610321101411012073803863794539583937934385552616060525450579379414088286110792234831115706130589810688 - (13293314685692051974898318676102578166161893929641414515392878382349140982461536987620091880082242125790086689546054378664320161318203040555726468451 : Int) * 1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085) * (1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280 : Int) = (207798128294106110092007930347966446603367148573512534098558610206338501859608487199110466215954438011067606786729704430821828764461293760471779421895989480855529 : Int) * 1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085 * 55764531988718552104889115526092904425781518961776420169662610321101411012073803863794539583937934385552616060525450579379414088286110792234831115706130589810688 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) / ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2))))) = N3.frac (207798128294106110092007930347966446603367148573512534098558610206338501859608487199110466215954438011067606786729704430821828764461293760471779421895989480855529) (1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G016082P00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((207798128294106110092007930347966446603367148573512534098558610206338501859608487199110466215954438011067606786729704430821828764461293760471779421895989480855529 : Int) * 1 + (0 : Int) * 1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280) * (1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280 : Int) = (207798128294106110092007930347966446603367148573512534098558610206338501859608487199110466215954438011067606786729704430821828764461293760471779421895989480855529 : Int) * 1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) / ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2))))) + ((q11EdgeS005G016082P00LogK : Rat) * L2.lo)) = N3.frac (207798128294106110092007930347966446603367148573512534098558610206338501859608487199110466215954438011067606786729704430821828764461293760471779421895989480855529) (1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (55764531988718552104889115526092904425781518961776420169662610321101411012073803863794539583937934385552616060525450579379414088286110792234831115706130589810688 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((210407167576006331168124371587910657215802514211386288280104303610487782579596101267920392393299216499526587353018904230842328364147627448 : Int) * 55764531988718552104889115526092904425781518961776420169662610321101411012073803863794539583937934385552616060525450579379414088286110792234831115706130589810688 + (13293314685692051974898318676102578166161893929641414515392878382349140982461536987620091880082242125790086689546054378664320161318203040555726468451 : Int) * 1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085) * (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 : Int) = (623394384883780594891449916761138154864472729318815410627936386215708722200883867105402167716501524140011866994026022828315552275036956499160340600149098354096197 : Int) * 1035186012468171990146013423548344870501479590813534706594751345888907828298676973702945788824724644959775611836569420399398468330142617085 * 55764531988718552104889115526092904425781518961776420169662610321101411012073803863794539583937934385552616060525450579379414088286110792234831115706130589810688 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) / ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2))))) = N3.frac (623394384883780594891449916761138154864472729318815410627936386215708722200883867105402167716501524140011866994026022828315552275036956499160340600149098354096197) (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1347325513427 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((623394384883780594891449916761138154864472729318815410627936386215708722200883867105402167716501524140011866994026022828315552275036956499160340600149098354096197 : Int) * 1347325513427 + (1 : Int) * 3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840) * (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 : Int) = (623394384886056993006689569593691300166958303715606814128560050138389253429476426809313182588628195081125781682695435942343817827650891439090173187103812390402117 : Int) * 3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 * 1347325513427 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) / ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2))))) + ((q11EdgeS005G016082P00LogUp - q11EdgeS005G016082P00LogDown) / q11EdgeS005G016082P00LogDown)) = N3.frac (623394384886056993006689569593691300166958303715606814128560050138389253429476426809313182588628195081125781682695435942343817827650891439090173187103812390402117) (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G016082P00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((623394384886056993006689569593691300166958303715606814128560050138389253429476426809313182588628195081125781682695435942343817827650891439090173187103812390402117 : Int) * 1 + (0 : Int) * 3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840) * (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 : Int) = (623394384886056993006689569593691300166958303715606814128560050138389253429476426809313182588628195081125781682695435942343817827650891439090173187103812390402117 : Int) * 3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) / ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2))))) + ((q11EdgeS005G016082P00LogUp - q11EdgeS005G016082P00LogDown) / q11EdgeS005G016082P00LogDown)) + ((q11EdgeS005G016082P00LogK : Rat) * L2.hi)) = N3.frac (623394384886056993006689569593691300166958303715606814128560050138389253429476426809313182588628195081125781682695435942343817827650891439090173187103812390402117) (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280 : Nat) := by decide +kernel
  have hInt113 : (223481697521 : Int) * 1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280 ≤ (207798128294106110092007930347966446603367148573512534098558610206338501859608487199110466215954438011067606786729704430821828764461293760471779421895989480855529 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (207798128294106110092007930347966446603367148573512534098558610206338501859608487199110466215954438011067606786729704430821828764461293760471779421895989480855529 : Int) * 1099511627776 < ((223481697521 : Int)+1) * 1022349753126506788589633784645036581139327847632567703110481189220192535221353070836233225705528797068464627776299927288622591618578697857638570454612394146529280 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) / ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2))))) + ((q11EdgeS005G016082P00LogK : Rat) * L2.lo))) = N3.frac (223481697521) 1099511627776 := root129_rdn_cert (223481697521 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 : Nat) := by decide +kernel
  have hInt117 : ((223481697523 : Int)-1) * 3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 < (623394384886056993006689569593691300166958303715606814128560050138389253429476426809313182588628195081125781682695435942343817827650891439090173187103812390402117 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (623394384886056993006689569593691300166958303715606814128560050138389253429476426809313182588628195081125781682695435942343817827650891439090173187103812390402117 : Int) * 1099511627776 ≤ (223481697523 : Int) * 3067049259379520365768901353935109743417983542897703109331443567660577605664059212508699677116586391205393883328899781865867774855736093572915711363837182439587840 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) / ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2))))) + ((q11EdgeS005G016082P00LogUp - q11EdgeS005G016082P00LogDown) / q11EdgeS005G016082P00LogDown)) + ((q11EdgeS005G016082P00LogK : Rat) * L2.hi))) = N3.frac (223481697523) 1099511627776 := root129_rup_cert (223481697523 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G016082P00LogPositive.lo = N3.frac (223481697521) (1099511627776) := by simp only [q11EdgeS005G016082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G016082P00LogPositive.hi = N3.frac (223481697523) (1099511627776) := by simp only [q11EdgeS005G016082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (223481697521 : Int) * 1099511627776 = (223481697521 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) / ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2))))) + ((q11EdgeS005G016082P00LogK : Rat) * L2.lo))) = q11EdgeS005G016082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (223481697523 : Int) * 1099511627776 = (223481697523 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P00LogY * q11EdgeS005G016082P00LogP6) / ((1 : Rat) - (q11EdgeS005G016082P00LogY ^ 2))))) + ((q11EdgeS005G016082P00LogUp - q11EdgeS005G016082P00LogDown) / q11EdgeS005G016082P00LogDown)) + ((q11EdgeS005G016082P00LogK : Rat) * L2.hi))) = q11EdgeS005G016082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G016082P00LogValue : QI := ⟨((223481697521 : Rat) / 1099511627776), ((223481697523 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P00LogValue_exact : logI q11EdgeS005G016082P00LogArgument = q11EdgeS005G016082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082P00LogArgument q11EdgeS005G016082P00LogK q11EdgeS005G016082P00LogPositive q11EdgeS005G016082P00LogValue q11EdgeS005G016082P00LogK_exact q11EdgeS005G016082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P00LogArgument = N3.frac (34641055854001844742807130135924541313441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (34641055854001844742807130135924541313441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P00LogPositive.lo = N3.frac (223481697521) (1099511627776) := by simp only [q11EdgeS005G016082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082P00LogPositive.hi = N3.frac (223481697523) (1099511627776) := by simp only [q11EdgeS005G016082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082P00LogValue.lo = N3.frac (223481697521) (1099511627776) := by simp only [q11EdgeS005G016082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082P00LogValue.hi = N3.frac (223481697523) (1099511627776) := by simp only [q11EdgeS005G016082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (223481697521 : Int) * 1099511627776 = (223481697521 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082P00LogPositive.lo = q11EdgeS005G016082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (223481697523 : Int) * 1099511627776 = (223481697523 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082P00LogPositive.hi = q11EdgeS005G016082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082P00AtanMagnitude : Rat := ((20180735298523499493 : Rat) / 58666379885000000000)
def q11EdgeS005G016082P00AtanReduced : Rat := ((20180735298523499493 : Rat) / 58666379885000000000)
def q11EdgeS005G016082P00AtanRatio : Rat := ((22056561309093997972 : Rat) / 254846254838523499493)
def q11EdgeS005G016082P00AtanDown : Rat := ((95161083075 : Rat) / 1099511627776)
def q11EdgeS005G016082P00AtanUp : Rat := ((23790270769 : Rat) / 274877906944)
def q11EdgeS005G016082P00AtanIndex : Nat := 1
theorem q11EdgeS005G016082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082P00AtanArgument = q11EdgeS005G016082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082P00AtanArgument = N3.frac (20180735298523499493) (58666379885000000000) := by simp only [q11EdgeS005G016082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 58666379885000000000 ≤ (20180735298523499493 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G016082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P00AtanMagnitude = N3.frac (20180735298523499493) (58666379885000000000) := by simp only [q11EdgeS005G016082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (20180735298523499493 : Int) * 58666379885000000000 = (20180735298523499493 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P00AtanArgument = q11EdgeS005G016082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082P00AtanMagnitude = q11EdgeS005G016082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G016082P00AtanMagnitude = N3.frac (20180735298523499493) (58666379885000000000) := by simp only [q11EdgeS005G016082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (20180735298523499493 : Int) * 1 ≤ (1 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P00AtanReduced = N3.frac (20180735298523499493) (58666379885000000000) := by simp only [q11EdgeS005G016082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (20180735298523499493 : Int) * 58666379885000000000 = (20180735298523499493 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P00AtanMagnitude = q11EdgeS005G016082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P00AtanIndex_exact : atIdx q11EdgeS005G016082P00AtanReduced = q11EdgeS005G016082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G016082P00AtanReduced = N3.frac (20180735298523499493) (58666379885000000000) := by simp only [q11EdgeS005G016082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 58666379885000000000 ≤ (20180735298523499493 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (20180735298523499493 : Int) * 8 < (3 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G016082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G016082P00AtanIndex]
theorem q11EdgeS005G016082P00AtanRatio_exact : (q11EdgeS005G016082P00AtanReduced - (q11EdgeS005G016082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082P00AtanReduced * ((q11EdgeS005G016082P00AtanIndex : Rat) / 4)) = q11EdgeS005G016082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G016082P00AtanReduced = N3.frac (20180735298523499493) (58666379885000000000) := by simp only [q11EdgeS005G016082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G016082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G016082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((20180735298523499493 : Int) * 4 - (1 : Int) * 58666379885000000000) * (58666379885000000000 : Int) = (5514140327273499493 : Int) * 58666379885000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082P00AtanReduced - ((q11EdgeS005G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (5514140327273499493) (58666379885000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (234665519540000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20180735298523499493 : Int) * (1 : Int) * (234665519540000000000 : Int) = (20180735298523499493 : Int) * 58666379885000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P00AtanReduced * ((q11EdgeS005G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (20180735298523499493) (234665519540000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (234665519540000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (234665519540000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 234665519540000000000 + (20180735298523499493 : Int) * 1) * (234665519540000000000 : Int) = (254846254838523499493 : Int) * 1 * 234665519540000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082P00AtanReduced * ((q11EdgeS005G016082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (254846254838523499493) (234665519540000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (234665519540000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (254846254838523499493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (254846254838523499493 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5514140327273499493 : Int) * 234665519540000000000 * (254846254838523499493 : Int) = (22056561309093997972 : Int) * 58666379885000000000 * (254846254838523499493 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082P00AtanReduced - ((q11EdgeS005G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P00AtanReduced * ((q11EdgeS005G016082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22056561309093997972) (254846254838523499493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082P00AtanRatio = N3.frac (22056561309093997972) (254846254838523499493) := by simp only [q11EdgeS005G016082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (254846254838523499493 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (254846254838523499493 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (22056561309093997972 : Int) * 254846254838523499493 = (22056561309093997972 : Int) * 254846254838523499493 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082P00AtanReduced - ((q11EdgeS005G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P00AtanReduced * ((q11EdgeS005G016082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082P00AtanDown_exact : rdn q11EdgeS005G016082P00AtanRatio = q11EdgeS005G016082P00AtanDown := by
  have hBridge1 : q11EdgeS005G016082P00AtanRatio = N3.frac (22056561309093997972) (254846254838523499493) := by simp only [q11EdgeS005G016082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (254846254838523499493 : Nat) := by decide +kernel
  have hInt3 : (95161083075 : Int) * 254846254838523499493 ≤ (22056561309093997972 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (22056561309093997972 : Int) * 1099511627776 < ((95161083075 : Int)+1) * 254846254838523499493 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082P00AtanRatio) = N3.frac (95161083075) 1099511627776 := root129_rdn_cert (95161083075 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (95161083075 : Int) * 1099511627776 = (95161083075 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082P00AtanRatio) = q11EdgeS005G016082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082P00AtanUp_exact : rup q11EdgeS005G016082P00AtanRatio = q11EdgeS005G016082P00AtanUp := by
  have hBridge1 : q11EdgeS005G016082P00AtanRatio = N3.frac (22056561309093997972) (254846254838523499493) := by simp only [q11EdgeS005G016082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (254846254838523499493 : Nat) := by decide +kernel
  have hInt3 : ((95161083076 : Int)-1) * 254846254838523499493 < (22056561309093997972 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (22056561309093997972 : Int) * 1099511627776 ≤ (95161083076 : Int) * 254846254838523499493 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082P00AtanRatio) = N3.frac (95161083076) 1099511627776 := root129_rup_cert (95161083076 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P00AtanUp = N3.frac (23790270769) (274877906944) := by simp only [q11EdgeS005G016082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (95161083076 : Int) * 274877906944 = (23790270769 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082P00AtanRatio) = q11EdgeS005G016082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082P00AtanH0 : Rat := ((198338997098491890065713172035196812119728789953600713235473721169026100163791151279930495257288709810672862232779492420577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G016082P00AtanH1 : Rat := ((163735737768522082175228551699347680956371218545792035114148900356940258548088294627070305458791477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G016082P00AtanH2 : Rat := ((135323523737758676870210283274449171070242862664473809860033543593558225877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G016082P00AtanH3 : Rat := ((15983429353007019466315329737950820631359026637111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G016082P00AtanH4 : Rat := ((13216683330172857458667311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G016082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P00AtanP1 : Rat := ((9055631732007051455625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G016082P00AtanP2 : Rat := ((82004466065733030594629129508026431344140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G016082P00AtanP3 : Rat := ((742602245071147480546764708742756495044777482482262816720947265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G016082P00AtanP4 : Rat := ((6724732454725960149269279777855549603757603328210442071067633138794078080151519775390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G016082P00AtanP5 : Rat := ((60896700606274077244384843998662716606616637400902173065633086012724180187757727753647830080284976959228515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G016082P00AtanP6 : Rat := ((551458094384708582565304564386436464076080100512241231640921869374248823790495130116108846613478423560567286035389959812164306640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G016082P00AtanH6_exact : hsum (-q11EdgeS005G016082P00AtanDown ^ 2) 6 0 = q11EdgeS005G016082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge8 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (-9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082P00AtanH5_exact : hsum (-q11EdgeS005G016082P00AtanDown ^ 2) 5 1 = q11EdgeS005G016082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge8 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (-9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-9055631732007051455625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH6)) = q11EdgeS005G016082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P00AtanDown ^ 2) 5 0 q11EdgeS005G016082P00AtanH6 q11EdgeS005G016082P00AtanH5 q11EdgeS005G016082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6567223d453681fe : q11EdgeS005G016082P00AtanH4 = N3.frac (13216683330172857458667311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanH4_exact : hsum (-q11EdgeS005G016082P00AtanDown ^ 2) 4 2 = q11EdgeS005G016082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge8 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (-9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P00AtanH4 = N3.frac (13216683330172857458667311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6567223d453681fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9055631732007051455625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9055631732007051455625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH5) = N3.frac (-9055631732007051455625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9055631732007051455625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13216683330172857458667311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH5)) = N3.frac (13216683330172857458667311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13216683330172857458667311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13216683330172857458667311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH5)) = q11EdgeS005G016082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P00AtanDown ^ 2) 4 1 q11EdgeS005G016082P00AtanH5 q11EdgeS005G016082P00AtanH4 q11EdgeS005G016082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_42694e7ed95d68b2 : q11EdgeS005G016082P00AtanH3 = N3.frac (15983429353007019466315329737950820631359026637111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanH3_exact : hsum (-q11EdgeS005G016082P00AtanDown ^ 2) 3 3 = q11EdgeS005G016082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge8 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (-9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P00AtanH3 = N3.frac (15983429353007019466315329737950820631359026637111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42694e7ed95d68b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P00AtanH4 = N3.frac (13216683330172857458667311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6567223d453681fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9055631732007051455625 : Int) * (13216683330172857458667311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13298379661844661989314774561184654979461619375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH4) = N3.frac (-13298379661844661989314774561184654979461619375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13298379661844661989314774561184654979461619375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15983429353007019466315329737950820631359026637111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH4)) = N3.frac (15983429353007019466315329737950820631359026637111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15983429353007019466315329737950820631359026637111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15983429353007019466315329737950820631359026637111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH4)) = q11EdgeS005G016082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P00AtanDown ^ 2) 3 2 q11EdgeS005G016082P00AtanH4 q11EdgeS005G016082P00AtanH3 q11EdgeS005G016082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_45ef8a7cc4db2e9e : q11EdgeS005G016082P00AtanH2 = N3.frac (135323523737758676870210283274449171070242862664473809860033543593558225877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanH2_exact : hsum (-q11EdgeS005G016082P00AtanDown ^ 2) 2 4 = q11EdgeS005G016082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge8 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (-9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P00AtanH2 = N3.frac (135323523737758676870210283274449171070242862664473809860033543593558225877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45ef8a7cc4db2e9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P00AtanH3 = N3.frac (15983429353007019466315329737950820631359026637111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42694e7ed95d68b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9055631732007051455625 : Int) * (15983429353007019466315329737950820631359026637111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-144740050035383301540724856551110929694679478989769983066026781194699375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH3) = N3.frac (-144740050035383301540724856551110929694679478989769983066026781194699375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-144740050035383301540724856551110929694679478989769983066026781194699375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135323523737758676870210283274449171070242862664473809860033543593558225877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH3)) = N3.frac (135323523737758676870210283274449171070242862664473809860033543593558225877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135323523737758676870210283274449171070242862664473809860033543593558225877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135323523737758676870210283274449171070242862664473809860033543593558225877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH3)) = q11EdgeS005G016082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P00AtanDown ^ 2) 2 3 q11EdgeS005G016082P00AtanH3 q11EdgeS005G016082P00AtanH2 q11EdgeS005G016082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec38a5d43f9430be : q11EdgeS005G016082P00AtanH1 = N3.frac (163735737768522082175228551699347680956371218545792035114148900356940258548088294627070305458791477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanH1_exact : hsum (-q11EdgeS005G016082P00AtanDown ^ 2) 1 5 = q11EdgeS005G016082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge8 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (-9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P00AtanH1 = N3.frac (163735737768522082175228551699347680956371218545792035114148900356940258548088294627070305458791477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec38a5d43f9430be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P00AtanH2 = N3.frac (135323523737758676870210283274449171070242862664473809860033543593558225877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45ef8a7cc4db2e9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9055631732007051455625 : Int) * (135323523737758676870210283274449171070242862664473809860033543593558225877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-245087999129331389729373225235943956012343225223409390591101148456886779007009241565925078441625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH2) = N3.frac (-245087999129331389729373225235943956012343225223409390591101148456886779007009241565925078441625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-245087999129331389729373225235943956012343225223409390591101148456886779007009241565925078441625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163735737768522082175228551699347680956371218545792035114148900356940258548088294627070305458791477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH2)) = N3.frac (163735737768522082175228551699347680956371218545792035114148900356940258548088294627070305458791477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163735737768522082175228551699347680956371218545792035114148900356940258548088294627070305458791477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163735737768522082175228551699347680956371218545792035114148900356940258548088294627070305458791477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH2)) = q11EdgeS005G016082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P00AtanDown ^ 2) 1 4 q11EdgeS005G016082P00AtanH2 q11EdgeS005G016082P00AtanH1 q11EdgeS005G016082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c432c6a2e1847ded : q11EdgeS005G016082P00AtanH0 = N3.frac (198338997098491890065713172035196812119728789953600713235473721169026100163791151279930495257288709810672862232779492420577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanH0_exact : hsum (-q11EdgeS005G016082P00AtanDown ^ 2) 0 6 = q11EdgeS005G016082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge8 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (-9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P00AtanH0 = N3.frac (198338997098491890065713172035196812119728789953600713235473721169026100163791151279930495257288709810672862232779492420577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c432c6a2e1847ded
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P00AtanH1 = N3.frac (163735737768522082175228551699347680956371218545792035114148900356940258548088294627070305458791477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec38a5d43f9430be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9055631732007051455625 : Int) * (163735737768522082175228551699347680956371218545792035114148900356940258548088294627070305458791477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-494243514200071337792604209035102203658556094249497252487049284603766731505620706552196945281903209891682009122064569375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH1) = N3.frac (-494243514200071337792604209035102203658556094249497252487049284603766731505620706552196945281903209891682009122064569375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-494243514200071337792604209035102203658556094249497252487049284603766731505620706552196945281903209891682009122064569375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198338997098491890065713172035196812119728789953600713235473721169026100163791151279930495257288709810672862232779492420577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH1)) = N3.frac (198338997098491890065713172035196812119728789953600713235473721169026100163791151279930495257288709810672862232779492420577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198338997098491890065713172035196812119728789953600713235473721169026100163791151279930495257288709810672862232779492420577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198338997098491890065713172035196812119728789953600713235473721169026100163791151279930495257288709810672862232779492420577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P00AtanDown ^ 2)) * q11EdgeS005G016082P00AtanH1)) = q11EdgeS005G016082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P00AtanDown ^ 2) 0 5 q11EdgeS005G016082P00AtanH1 q11EdgeS005G016082P00AtanH0 q11EdgeS005G016082P00AtanH1_exact hBridge33
theorem q11EdgeS005G016082P00AtanP0_exact : (q11EdgeS005G016082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G016082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a9968eb2b0a7e12 : q11EdgeS005G016082P00AtanP1 = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanP1_exact : (q11EdgeS005G016082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G016082P00AtanP1 = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a9968eb2b0a7e12
  have hBridge2 : q11EdgeS005G016082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge10 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9055631732007051455625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P00AtanP0 * (q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9055631732007051455625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9055631732007051455625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P00AtanP0 * (q11EdgeS005G016082P00AtanDown ^ 2)) = q11EdgeS005G016082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00AtanDown ^ 2) 0 q11EdgeS005G016082P00AtanP0 q11EdgeS005G016082P00AtanP1 q11EdgeS005G016082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a3789938e4e4cacd : q11EdgeS005G016082P00AtanP2 = N3.frac (82004466065733030594629129508026431344140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanP2_exact : (q11EdgeS005G016082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G016082P00AtanP2 = N3.frac (82004466065733030594629129508026431344140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a3789938e4e4cacd
  have hBridge2 : q11EdgeS005G016082P00AtanP1 = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a9968eb2b0a7e12
  have hBridge3 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge10 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9055631732007051455625 : Int) * (9055631732007051455625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (82004466065733030594629129508026431344140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P00AtanP1 * (q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (82004466065733030594629129508026431344140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82004466065733030594629129508026431344140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (82004466065733030594629129508026431344140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P00AtanP1 * (q11EdgeS005G016082P00AtanDown ^ 2)) = q11EdgeS005G016082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00AtanDown ^ 2) 1 q11EdgeS005G016082P00AtanP1 q11EdgeS005G016082P00AtanP2 q11EdgeS005G016082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c05225a356d18259 : q11EdgeS005G016082P00AtanP3 = N3.frac (742602245071147480546764708742756495044777482482262816720947265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanP3_exact : (q11EdgeS005G016082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G016082P00AtanP3 = N3.frac (742602245071147480546764708742756495044777482482262816720947265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c05225a356d18259
  have hBridge2 : q11EdgeS005G016082P00AtanP2 = N3.frac (82004466065733030594629129508026431344140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a3789938e4e4cacd
  have hBridge3 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge10 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82004466065733030594629129508026431344140625 : Int) * (9055631732007051455625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (742602245071147480546764708742756495044777482482262816720947265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P00AtanP2 * (q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (742602245071147480546764708742756495044777482482262816720947265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (742602245071147480546764708742756495044777482482262816720947265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (742602245071147480546764708742756495044777482482262816720947265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P00AtanP2 * (q11EdgeS005G016082P00AtanDown ^ 2)) = q11EdgeS005G016082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00AtanDown ^ 2) 2 q11EdgeS005G016082P00AtanP2 q11EdgeS005G016082P00AtanP3 q11EdgeS005G016082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cf0db92c25e7af3b : q11EdgeS005G016082P00AtanP4 = N3.frac (6724732454725960149269279777855549603757603328210442071067633138794078080151519775390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanP4_exact : (q11EdgeS005G016082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G016082P00AtanP4 = N3.frac (6724732454725960149269279777855549603757603328210442071067633138794078080151519775390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf0db92c25e7af3b
  have hBridge2 : q11EdgeS005G016082P00AtanP3 = N3.frac (742602245071147480546764708742756495044777482482262816720947265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c05225a356d18259
  have hBridge3 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge10 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (742602245071147480546764708742756495044777482482262816720947265625 : Int) * (9055631732007051455625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6724732454725960149269279777855549603757603328210442071067633138794078080151519775390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P00AtanP3 * (q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (6724732454725960149269279777855549603757603328210442071067633138794078080151519775390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6724732454725960149269279777855549603757603328210442071067633138794078080151519775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6724732454725960149269279777855549603757603328210442071067633138794078080151519775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P00AtanP3 * (q11EdgeS005G016082P00AtanDown ^ 2)) = q11EdgeS005G016082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00AtanDown ^ 2) 3 q11EdgeS005G016082P00AtanP3 q11EdgeS005G016082P00AtanP4 q11EdgeS005G016082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b1d9c31a5102f7d7 : q11EdgeS005G016082P00AtanP5 = N3.frac (60896700606274077244384843998662716606616637400902173065633086012724180187757727753647830080284976959228515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanP5_exact : (q11EdgeS005G016082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G016082P00AtanP5 = N3.frac (60896700606274077244384843998662716606616637400902173065633086012724180187757727753647830080284976959228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1d9c31a5102f7d7
  have hBridge2 : q11EdgeS005G016082P00AtanP4 = N3.frac (6724732454725960149269279777855549603757603328210442071067633138794078080151519775390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf0db92c25e7af3b
  have hBridge3 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge10 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6724732454725960149269279777855549603757603328210442071067633138794078080151519775390625 : Int) * (9055631732007051455625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (60896700606274077244384843998662716606616637400902173065633086012724180187757727753647830080284976959228515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P00AtanP4 * (q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (60896700606274077244384843998662716606616637400902173065633086012724180187757727753647830080284976959228515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60896700606274077244384843998662716606616637400902173065633086012724180187757727753647830080284976959228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (60896700606274077244384843998662716606616637400902173065633086012724180187757727753647830080284976959228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P00AtanP4 * (q11EdgeS005G016082P00AtanDown ^ 2)) = q11EdgeS005G016082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00AtanDown ^ 2) 4 q11EdgeS005G016082P00AtanP4 q11EdgeS005G016082P00AtanP5 q11EdgeS005G016082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d60868728154697f : q11EdgeS005G016082P00AtanP6 = N3.frac (551458094384708582565304564386436464076080100512241231640921869374248823790495130116108846613478423560567286035389959812164306640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanP6_exact : (q11EdgeS005G016082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G016082P00AtanP6 = N3.frac (551458094384708582565304564386436464076080100512241231640921869374248823790495130116108846613478423560567286035389959812164306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d60868728154697f
  have hBridge2 : q11EdgeS005G016082P00AtanP5 = N3.frac (60896700606274077244384843998662716606616637400902173065633086012724180187757727753647830080284976959228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1d9c31a5102f7d7
  have hBridge3 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95161083075 : Int) * (95161083075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9055631732007051455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P00AtanDown ^ 2) = (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanDown) := pow_two q11EdgeS005G016082P00AtanDown
  have hBridge10 : (q11EdgeS005G016082P00AtanDown ^ 2) = N3.frac (9055631732007051455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60896700606274077244384843998662716606616637400902173065633086012724180187757727753647830080284976959228515625 : Int) * (9055631732007051455625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (551458094384708582565304564386436464076080100512241231640921869374248823790495130116108846613478423560567286035389959812164306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P00AtanP5 * (q11EdgeS005G016082P00AtanDown ^ 2)) = N3.frac (551458094384708582565304564386436464076080100512241231640921869374248823790495130116108846613478423560567286035389959812164306640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551458094384708582565304564386436464076080100512241231640921869374248823790495130116108846613478423560567286035389959812164306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (551458094384708582565304564386436464076080100512241231640921869374248823790495130116108846613478423560567286035389959812164306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P00AtanP5 * (q11EdgeS005G016082P00AtanDown ^ 2)) = q11EdgeS005G016082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P00AtanDown ^ 2) 5 q11EdgeS005G016082P00AtanP5 q11EdgeS005G016082P00AtanP6 q11EdgeS005G016082P00AtanP5_exact hBridge19
def q11EdgeS005G016082P00AtanSeries : QI := ⟨((296626873762699852138857212029682658885200604405282256945026569964208557003807768868468505449172342851838864649522970257612562212434450786243496131049578586825 : Rat) / (1001 * 2 ^ 520)), ((296626873765832803949551467417738652728640259049817821265015246845854960921418256486377403879807513004131062571166548761508373560781572976861349561269593021751 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G016082P00AtanShifted : QI := ⟨((542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461 : Rat) / (477313995361328125 * 2 ^ 520)), ((542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G016082P00AtanPositive : QI := ⟨((542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461 : Rat) / (477313995361328125 * 2 ^ 520)), ((542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G016082P00AtanValue : QI := ⟨((364281428051 : Rat) / 1099511627776), ((364281428053 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3fbeffefad2138c4 : q11EdgeS005G016082P00AtanSeries.lo = N3.frac (296626873762699852138857212029682658885200604405282256945026569964208557003807768868468505449172342851838864649522970257612562212434450786243496131049578586825) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a689efb55e9ace4 : q11EdgeS005G016082P00AtanSeries.hi = N3.frac (296626873765832803949551467417738652728640259049817821265015246845854960921418256486377403879807513004131062571166548761508373560781572976861349561269593021751) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanSeries_exact : atser q11EdgeS005G016082P00AtanRatio = q11EdgeS005G016082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082P00AtanRatio q11EdgeS005G016082P00AtanDown q11EdgeS005G016082P00AtanUp q11EdgeS005G016082P00AtanH0 q11EdgeS005G016082P00AtanP6 q11EdgeS005G016082P00AtanSeries
    q11EdgeS005G016082P00AtanDown_exact q11EdgeS005G016082P00AtanUp_exact q11EdgeS005G016082P00AtanH0_exact q11EdgeS005G016082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P00AtanDown = N3.frac (95161083075) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P00AtanUp = N3.frac (23790270769) (274877906944) := by simp only [q11EdgeS005G016082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P00AtanH0 = N3.frac (198338997098491890065713172035196812119728789953600713235473721169026100163791151279930495257288709810672862232779492420577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c432c6a2e1847ded
  have hBridge7 : q11EdgeS005G016082P00AtanP6 = N3.frac (551458094384708582565304564386436464076080100512241231640921869374248823790495130116108846613478423560567286035389959812164306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d60868728154697f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (95161083075 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G016082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (95161083075 : Int) * (198338997098491890065713172035196812119728789953600713235473721169026100163791151279930495257288709810672862232779492420577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (18874153779901770707757098373163130662100678227243822867580166817145078834529800853899358439404744413553007764581559266390860736434275 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanH0) = N3.frac (18874153779901770707757098373163130662100678227243822867580166817145078834529800853899358439404744413553007764581559266390860736434275) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (95161083075 : Int) * (551458094384708582565304564386436464076080100512241231640921869374248823790495130116108846613478423560567286035389959812164306640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (52477349532124444435162444264254366761153111565199737898622084581107190586448343472361968348327652679167180800541031355706278979778289794921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanP6) = N3.frac (52477349532124444435162444264254366761153111565199737898622084581107190586448343472361968348327652679167180800541031355706278979778289794921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (52477349532124444435162444264254366761153111565199737898622084581107190586448343472361968348327652679167180800541031355706278979778289794921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (52477349532124444435162444264254366761153111565199737898622084581107190586448343472361968348327652679167180800541031355706278979778289794921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanP6) / (13 : Rat)) = N3.frac (52477349532124444435162444264254366761153111565199737898622084581107190586448343472361968348327652679167180800541031355706278979778289794921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((18874153779901770707757098373163130662100678227243822867580166817145078834529800853899358439404744413553007764581559266390860736434275 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (52477349532124444435162444264254366761153111565199737898622084581107190586448343472361968348327652679167180800541031355706278979778289794921875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (296626873762699852138857212029682658885200604405282256945026569964208557003807768868468505449172342851838864649522970257612562212434450786243496131049578586825 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanH0) - ((q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanP6) / (13 : Rat))) = N3.frac (296626873762699852138857212029682658885200604405282256945026569964208557003807768868468505449172342851838864649522970257612562212434450786243496131049578586825) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((18874153779901770707757098373163130662100678227243822867580166817145078834529800853899358439404744413553007764581559266390860736434275 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (52477349532124444435162444264254366761153111565199737898622084581107190586448343472361968348327652679167180800541031355706278979778289794921875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (296626873762707933650685159194125673901617299577763474524207610723844944804833259375818818494067086594964507108035562003455845531263229553206381987677996555575 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanH0) + ((q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanP6) / (13 : Rat))) = N3.frac (296626873762707933650685159194125673901617299577763474524207610723844944804833259375818818494067086594964507108035562003455845531263229553206381987677996555575) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((23790270769 : Int) * 1099511627776 - (95161083075 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082P00AtanUp - q11EdgeS005G016082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((296626873762707933650685159194125673901617299577763474524207610723844944804833259375818818494067086594964507108035562003455845531263229553206381987677996555575 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (296626873765832803949551467417738652728640259049817821265015246845854960921418256486377403879807513004131062571166548761508373560781572976861349561269593021751 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanH0) + ((q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P00AtanUp - q11EdgeS005G016082P00AtanDown)) = N3.frac (296626873765832803949551467417738652728640259049817821265015246845854960921418256486377403879807513004131062571166548761508373560781572976861349561269593021751) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G016082P00AtanSeries.lo = N3.frac (296626873762699852138857212029682658885200604405282256945026569964208557003807768868468505449172342851838864649522970257612562212434450786243496131049578586825) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fbeffefad2138c4
  have hBridge52 : q11EdgeS005G016082P00AtanSeries.hi = N3.frac (296626873765832803949551467417738652728640259049817821265015246845854960921418256486377403879807513004131062571166548761508373560781572976861349561269593021751) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a689efb55e9ace4
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (296626873762699852138857212029682658885200604405282256945026569964208557003807768868468505449172342851838864649522970257612562212434450786243496131049578586825 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (296626873762699852138857212029682658885200604405282256945026569964208557003807768868468505449172342851838864649522970257612562212434450786243496131049578586825 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanH0) - ((q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanP6) / (13 : Rat))) = q11EdgeS005G016082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (296626873765832803949551467417738652728640259049817821265015246845854960921418256486377403879807513004131062571166548761508373560781572976861349561269593021751 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (296626873765832803949551467417738652728640259049817821265015246845854960921418256486377403879807513004131062571166548761508373560781572976861349561269593021751 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanH0) + ((q11EdgeS005G016082P00AtanDown * q11EdgeS005G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P00AtanUp - q11EdgeS005G016082P00AtanDown)) = q11EdgeS005G016082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5097aaa1ac1d337b : q11EdgeS005G016082P00AtanShifted.lo = N3.frac (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_472bd553c34015dd : q11EdgeS005G016082P00AtanShifted.hi = N3.frac (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanShifted_exact : atanS q11EdgeS005G016082P00AtanReduced = q11EdgeS005G016082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082P00AtanReduced q11EdgeS005G016082P00AtanRatio q11EdgeS005G016082P00AtanIndex q11EdgeS005G016082P00AtanSeries q11EdgeS005G016082P00AtanShifted
    q11EdgeS005G016082P00AtanIndex_exact q11EdgeS005G016082P00AtanRatio_exact q11EdgeS005G016082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P00AtanSeries.lo = N3.frac (296626873762699852138857212029682658885200604405282256945026569964208557003807768868468505449172342851838864649522970257612562212434450786243496131049578586825) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fbeffefad2138c4
  have hBridge9 : q11EdgeS005G016082P00AtanSeries.hi = N3.frac (296626873765832803949551467417738652728640259049817821265015246845854960921418256486377403879807513004131062571166548761508373560781572976861349561269593021751) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a689efb55e9ace4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (296626873762699852138857212029682658885200604405282256945026569964208557003807768868468505449172342851838864649522970257612562212434450786243496131049578586825 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G016082P00AtanSeries.lo) = N3.frac (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (296626873765832803949551467417738652728640259049817821265015246845854960921418256486377403879807513004131062571166548761508373560781572976861349561269593021751 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G016082P00AtanSeries.hi) = N3.frac (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082P00AtanShifted.lo = N3.frac (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5097aaa1ac1d337b
  have hBridge21 : q11EdgeS005G016082P00AtanShifted.hi = N3.frac (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_472bd553c34015dd
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G016082P00AtanSeries.lo) = q11EdgeS005G016082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G016082P00AtanSeries.hi) = q11EdgeS005G016082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_87241071ea43ad12 : q11EdgeS005G016082P00AtanPositive.lo = N3.frac (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19261427f68d3d21 : q11EdgeS005G016082P00AtanPositive.hi = N3.frac (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P00AtanPositive_exact : atanP q11EdgeS005G016082P00AtanMagnitude = q11EdgeS005G016082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082P00AtanMagnitude q11EdgeS005G016082P00AtanReduced q11EdgeS005G016082P00AtanShifted q11EdgeS005G016082P00AtanPositive
    q11EdgeS005G016082P00AtanReduced_exact q11EdgeS005G016082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P00AtanMagnitude = N3.frac (20180735298523499493) (58666379885000000000) := by simp only [q11EdgeS005G016082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (20180735298523499493 : Int) * 1 ≤ (1 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P00AtanShifted.lo = N3.frac (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5097aaa1ac1d337b
  have hBridge10 : q11EdgeS005G016082P00AtanShifted.hi = N3.frac (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_472bd553c34015dd
  have hBridge11 : q11EdgeS005G016082P00AtanPositive.lo = N3.frac (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87241071ea43ad12
  have hBridge12 : q11EdgeS005G016082P00AtanPositive.hi = N3.frac (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19261427f68d3d21
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G016082P00AtanShifted.lo = q11EdgeS005G016082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G016082P00AtanShifted.hi = q11EdgeS005G016082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G016082P00AtanValue_exact : atanI q11EdgeS005G016082P00AtanArgument = q11EdgeS005G016082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082P00AtanArgument q11EdgeS005G016082P00AtanMagnitude q11EdgeS005G016082P00AtanPositive q11EdgeS005G016082P00AtanValue
    q11EdgeS005G016082P00AtanMagnitude_exact q11EdgeS005G016082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P00AtanArgument = N3.frac (20180735298523499493) (58666379885000000000) := by simp only [q11EdgeS005G016082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 58666379885000000000 ≤ (20180735298523499493 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G016082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P00AtanPositive.lo = N3.frac (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87241071ea43ad12
  have hBridge10 : q11EdgeS005G016082P00AtanPositive.hi = N3.frac (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19261427f68d3d21
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (364281428051 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 967048222246074979025090712648321934541393085739833662351859035652416396847064075627847881829418714037595513147489096304462722021513962593697448100681676857341681960784756736 rfl
  have hInt13 : (542799098466405117098153007319039562620715153487345278183295896435292261047820842611517634121499166764264393681386444076239572413148712981765414545194085691947987256623802461 : Int) * 1099511627776 < ((364281428051 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 671283777005944026916510730613891441143036258304720264784528294079698568253475539091228799379696316616423272258354719235650514879701676629493479957801011142658318039215243263 rfl
  have hBridge14 : (rdn q11EdgeS005G016082P00AtanPositive.lo) = N3.frac (364281428051) 1099511627776 := root129_rdn_cert (364281428051 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((364281428053 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 971285265522055908646781832930077450086159960476356612476276362863553826512304535911350775976763328758241012797829086201889017009616642050937283291639695814178505175976640511 rfl
  have hInt17 : (542799098467899024939628454900257678507468491988520223504605644902303642498671494133464363379662725657690754823519057503129032479014227035831601707692431446276899325143111587 : Int) * 1099511627776 ≤ (364281428053 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 667046733729963097294819610332135925598269383568197314660110966868561138588235078807725905232351701895777772608014729338224219891598997172253644766842992185821494824023359488 rfl
  have hBridge18 : (rup q11EdgeS005G016082P00AtanPositive.hi) = N3.frac (364281428053) 1099511627776 := root129_rup_cert (364281428053 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G016082P00AtanValue.lo = N3.frac (364281428051) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G016082P00AtanValue.hi = N3.frac (364281428053) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (364281428051 : Int) * 1099511627776 = (364281428051 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G016082P00AtanPositive.lo) = q11EdgeS005G016082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (364281428053 : Int) * 1099511627776 = (364281428053 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G016082P00AtanPositive.hi) = q11EdgeS005G016082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G016082P00 : EV := ⟨⟨((12821201241 : Rat) / 549755813888), ((12821201243 : Rat) / 549755813888)⟩, ⟨((223481697521 : Rat) / 2199023255552), ((223481697523 : Rat) / 2199023255552)⟩, ⟨((364281428051 : Rat) / 1099511627776), ((364281428053 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G016082P00AtU_exact : edge q11EdgeS005G016082P00U q11EdgeS005G016082Y = q11EdgeS005G016082P00 := by
  refine q11Edge082_exact q11EdgeS005G016082P00U q11EdgeS005G016082Y q11EdgeS005G016082P00LogArgument q11EdgeS005G016082P00AtanArgument q11EdgeS005G016082P00LogValue q11EdgeS005G016082P00AtanValue q11EdgeS005G016082P00
    q11EdgeS005G016082P00LogArgument_exact q11EdgeS005G016082P00AtanArgument_exact q11EdgeS005G016082P00LogValue_exact q11EdgeS005G016082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P00U = N3.frac (60542205895570498479) (168135417552297605000) := by simp only [q11EdgeS005G016082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 168135417552297605000 ≤ (60542205895570498479 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G016082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082P00LogValue.lo = N3.frac (223481697521) (1099511627776) := by simp only [q11EdgeS005G016082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082P00LogValue.hi = N3.frac (223481697523) (1099511627776) := by simp only [q11EdgeS005G016082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (223481697521 : Int) * (2199023255552 : Int) = (223481697521 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.lo) = N3.frac (223481697521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (223481697523 : Int) * (2199023255552 : Int) = (223481697523 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.hi) = N3.frac (223481697523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082P00AtanValue.lo = N3.frac (364281428051) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082P00AtanValue.hi = N3.frac (364281428053) (1099511627776) := by simp only [q11EdgeS005G016082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((223481697521 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1975541558031 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1975541558031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (60542205895570498479 : Int) * (-1975541558031 : Int) * (369733693279448362564672552960000 : Int) = (-119603643761568936246802975734849 : Int) * 168135417552297605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.lo) - (1 : Rat))) = N3.frac (-119603643761568936246802975734849) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (364281428051 : Int) * (577708895749138066507300864 : Int) = (200353806028971198320015625 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082P00AtanValue.lo) = N3.frac (200353806028971198320015625) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-119603643761568936246802975734849 : Int) * 577708895749138066507300864 + (200353806028971198320015625 : Int) * 369733693279448362564672552960000) * (369733693279448362564672552960000 : Int) = (8622792096972630678007024265151 : Int) * 369733693279448362564672552960000 * 577708895749138066507300864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P00AtanValue.lo)) = N3.frac (8622792096972630678007024265151) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((223481697523 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1975541558029 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1975541558029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (60542205895570498479 : Int) * (-1975541558029 : Int) * (369733693279448362564672552960000 : Int) = (-119603643761447851835011834737891 : Int) * 168135417552297605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.hi) - (1 : Rat))) = N3.frac (-119603643761447851835011834737891) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (364281428053 : Int) * (577708895749138066507300864 : Int) = (200353806030071192942859375 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082P00AtanValue.hi) = N3.frac (200353806030071192942859375) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (369733693279448362564672552960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-119603643761447851835011834737891 : Int) * 577708895749138066507300864 + (200353806030071192942859375 : Int) * 369733693279448362564672552960000) * (369733693279448362564672552960000 : Int) = (8622792097797711648418165262109 : Int) * 369733693279448362564672552960000 * 577708895749138066507300864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P00AtanValue.hi)) = N3.frac (8622792097797711648418165262109) (369733693279448362564672552960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (369733693279448362564672552960000 : Nat) := by decide +kernel
  have hInt79 : (25642402482 : Int) * 369733693279448362564672552960000 ≤ (8622792096972630678007024265151 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8622792096972630678007024265151 : Int) * 1099511627776 < ((25642402482 : Int)+1) * 369733693279448362564672552960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P00AtanValue.lo))) = N3.frac (25642402482) 1099511627776 := root129_rdn_cert (25642402482 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (369733693279448362564672552960000 : Nat) := by decide +kernel
  have hInt83 : ((25642402486 : Int)-1) * 369733693279448362564672552960000 < (8622792097797711648418165262109 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (8622792097797711648418165262109 : Int) * 1099511627776 ≤ (25642402486 : Int) * 369733693279448362564672552960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P00AtanValue.hi))) = N3.frac (25642402486) 1099511627776 := root129_rup_cert (25642402486 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082P00.g.lo = N3.frac (12821201241) (549755813888) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (25642402482 : Int) * 549755813888 = (12821201241 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P00AtanValue.lo))) = q11EdgeS005G016082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082P00.g.hi = N3.frac (12821201243) (549755813888) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (25642402486 : Int) * 549755813888 = (12821201243 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P00AtanValue.hi))) = q11EdgeS005G016082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082P00.l.lo = N3.frac (223481697521) (2199023255552) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (223481697521 : Int) * 2199023255552 = (223481697521 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.lo) = q11EdgeS005G016082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082P00.l.hi = N3.frac (223481697523) (2199023255552) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (223481697523 : Int) * 2199023255552 = (223481697523 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P00LogValue.hi) = q11EdgeS005G016082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082P00.a.lo = N3.frac (364281428051) (1099511627776) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (364281428051 : Int) * 1099511627776 = (364281428051 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082P00AtanValue.lo = q11EdgeS005G016082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082P00.a.hi = N3.frac (364281428053) (1099511627776) := by simp only [q11EdgeS005G016082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (364281428053 : Int) * 1099511627776 = (364281428053 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082P00AtanValue.hi = q11EdgeS005G016082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082P00_exact : edge (q11EdgeS005G016082X - pinnedEdge 0) q11EdgeS005G016082Y = q11EdgeS005G016082P00 := by
  rw [q11EdgeS005G016082P00U_exact]
  exact q11EdgeS005G016082P00AtU_exact

end Li2Lean.P0.Q11Data
end
