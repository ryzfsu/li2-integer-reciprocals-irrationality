/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G028.Coordinates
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

def q11EdgeS005G028082P03U : Rat := ((-2323918663412579982009 : Rat) / 4028452223184442701250)
def q11EdgeS005G028082P03LogArgument : Rat := ((11490230783407792200019912471988546763676081 : Rat) / 16228427314479678948767393867544396751562500)
def q11EdgeS005G028082P03AtanArgument : Rat := ((-2323918663412579982009 : Rat) / 2467718142181250000000)
theorem q11EdgeS005G028082P03U_exact : q11EdgeS005G028082X - pinnedEdge 3 = q11EdgeS005G028082P03U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4028452223184442701250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 32 - (20 : Int) * 16113808892737770805000) * (4028452223184442701250 : Int) = (-2323918663412579982009 : Int) * 16113808892737770805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X - pinnedEdge 3) = N3.frac (-2323918663412579982009) (4028452223184442701250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082P03U = N3.frac (-2323918663412579982009) (4028452223184442701250) := by simp only [q11EdgeS005G028082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4028452223184442701250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4028452223184442701250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2323918663412579982009 : Int) * 4028452223184442701250 = (-2323918663412579982009 : Int) * 4028452223184442701250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X - pinnedEdge 3) = q11EdgeS005G028082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082P03LogArgument_exact : q11EdgeS005G028082P03U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082P03LogArgument := by
  have hBridge1 : q11EdgeS005G028082P03U = N3.frac (-2323918663412579982009) (4028452223184442701250) := by simp only [q11EdgeS005G028082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4028452223184442701250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4028452223184442701250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16228427314479678948767393867544396751562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2323918663412579982009 : Int) * (-2323918663412579982009 : Int) * (16228427314479678948767393867544396751562500 : Int) = (5400597954157312209512060909488546763676081 : Int) * 4028452223184442701250 * 4028452223184442701250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P03U * q11EdgeS005G028082P03U) = N3.frac (5400597954157312209512060909488546763676081) (16228427314479678948767393867544396751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03U ^ 2) = (q11EdgeS005G028082P03U * q11EdgeS005G028082P03U) := pow_two q11EdgeS005G028082P03U
  have hBridge8 : (q11EdgeS005G028082P03U ^ 2) = N3.frac (5400597954157312209512060909488546763676081) (16228427314479678948767393867544396751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1974174513745000000 : Int) * (1974174513745000000 : Int) * (10386193481266994527211132075228413921 : Int) = (3897365010720307193925025000000000000 : Int) * 3222761778547554161 * 3222761778547554161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G028082Y * q11EdgeS005G028082Y) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G028082Y ^ 2) = (q11EdgeS005G028082Y * q11EdgeS005G028082Y) := pow_two q11EdgeS005G028082Y
  have hBridge16 : (q11EdgeS005G028082Y ^ 2) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := hBridge15.trans hBridge14
  have hInt17 : (16228427314479678948767393867544396751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16228427314479678948767393867544396751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((5400597954157312209512060909488546763676081 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 16228427314479678948767393867544396751562500) * (16228427314479678948767393867544396751562500 : Int) = (11490230783407792200019912471988546763676081 : Int) * 16228427314479678948767393867544396751562500 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082P03U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (11490230783407792200019912471988546763676081) (16228427314479678948767393867544396751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082P03LogArgument = N3.frac (11490230783407792200019912471988546763676081) (16228427314479678948767393867544396751562500) := by simp only [q11EdgeS005G028082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (16228427314479678948767393867544396751562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16228427314479678948767393867544396751562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11490230783407792200019912471988546763676081 : Int) * 16228427314479678948767393867544396751562500 = (11490230783407792200019912471988546763676081 : Int) * 16228427314479678948767393867544396751562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082P03U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082P03AtanArgument_exact : q11EdgeS005G028082P03U / q11EdgeS005G028082Y = q11EdgeS005G028082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G028082P03U = N3.frac (-2323918663412579982009) (4028452223184442701250) := by simp only [q11EdgeS005G028082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4028452223184442701250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2467718142181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2323918663412579982009 : Int) * 3222761778547554161 * (2467718142181250000000 : Int) = (-2323918663412579982009 : Int) * 4028452223184442701250 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P03U / q11EdgeS005G028082Y) = N3.frac (-2323918663412579982009) (2467718142181250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082P03AtanArgument = N3.frac (-2323918663412579982009) (2467718142181250000000) := by simp only [q11EdgeS005G028082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2467718142181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2467718142181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2323918663412579982009 : Int) * 2467718142181250000000 = (-2323918663412579982009 : Int) * 2467718142181250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P03U / q11EdgeS005G028082Y) = q11EdgeS005G028082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082P03LogK : Int := 0
def q11EdgeS005G028082P03LogDown : Rat := ((194622099039 : Rat) / 274877906944)
def q11EdgeS005G028082P03LogUp : Rat := ((778488396157 : Rat) / 1099511627776)
def q11EdgeS005G028082P03LogY : Rat := ((-80255807905 : Rat) / 469500005983)
theorem q11EdgeS005G028082P03LogK_exact : logRed q11EdgeS005G028082P03LogArgument = q11EdgeS005G028082P03LogK := by
  have hBridge1 : q11EdgeS005G028082P03LogArgument = N3.frac (11490230783407792200019912471988546763676081) (16228427314479678948767393867544396751562500) := by simp only [q11EdgeS005G028082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16228427314479678948767393867544396751562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-536495205793317884628579871964914764311679 : Int) * 11490230783407792200019912471988546763676081 + (379855275517480194611689043259449284923316 : Int) * 16228427314479678948767393867544396751562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082P03LogArgument.num = (11490230783407792200019912471988546763676081 : Int) ∧ q11EdgeS005G028082P03LogArgument.den = (16228427314479678948767393867544396751562500 : Nat) := N3.canonical hInt2 (-536495205793317884628579871964914764311679) (379855275517480194611689043259449284923316) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 11490230783407792200019912471988546763676081 := by decide +kernel
  have hInt6 : (11490230783407792200019912471988546763676081 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 11490230783407792200019912471988546763676081 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 16228427314479678948767393867544396751562500 := by decide +kernel
  have hInt9 : (16228427314479678948767393867544396751562500 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 16228427314479678948767393867544396751562500 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (16228427314479678948767393867544396751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16228427314479678948767393867544396751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11490230783407792200019912471988546763676081 : Int) * 1 * (16228427314479678948767393867544396751562500 : Int) = (11490230783407792200019912471988546763676081 : Int) * 16228427314479678948767393867544396751562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P03LogArgument / pow2z (0 : Int)) = N3.frac (11490230783407792200019912471988546763676081) (16228427314479678948767393867544396751562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16228427314479678948767393867544396751562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (11490230783407792200019912471988546763676081 : Int) * 3 ≤ (4 : Int) * 16228427314479678948767393867544396751562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G028082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (16228427314479678948767393867544396751562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 16228427314479678948767393867544396751562500 ≤ (11490230783407792200019912471988546763676081 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 143 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11490230783407792200019912471988546763676081 : Int) - (Nat.log2 16228427314479678948767393867544396751562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G028082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G028082P03LogDown_exact : rdn (q11EdgeS005G028082P03LogArgument / pow2z q11EdgeS005G028082P03LogK) = q11EdgeS005G028082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P03LogArgument = N3.frac (11490230783407792200019912471988546763676081) (16228427314479678948767393867544396751562500) := by simp only [q11EdgeS005G028082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16228427314479678948767393867544396751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16228427314479678948767393867544396751562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11490230783407792200019912471988546763676081 : Int) * 1 * (16228427314479678948767393867544396751562500 : Int) = (11490230783407792200019912471988546763676081 : Int) * 16228427314479678948767393867544396751562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P03LogArgument / pow2z q11EdgeS005G028082P03LogK) = N3.frac (11490230783407792200019912471988546763676081) (16228427314479678948767393867544396751562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16228427314479678948767393867544396751562500 : Nat) := by decide +kernel
  have hInt17 : (778488396156 : Int) * 16228427314479678948767393867544396751562500 ≤ (11490230783407792200019912471988546763676081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11490230783407792200019912471988546763676081 : Int) * 1099511627776 < ((778488396156 : Int)+1) * 16228427314479678948767393867544396751562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082P03LogArgument / pow2z q11EdgeS005G028082P03LogK)) = N3.frac (778488396156) 1099511627776 := root129_rdn_cert (778488396156 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P03LogDown = N3.frac (194622099039) (274877906944) := by simp only [q11EdgeS005G028082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (778488396156 : Int) * 274877906944 = (194622099039 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082P03LogArgument / pow2z q11EdgeS005G028082P03LogK)) = q11EdgeS005G028082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P03LogUp_exact : rup (q11EdgeS005G028082P03LogArgument / pow2z q11EdgeS005G028082P03LogK) = q11EdgeS005G028082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P03LogArgument = N3.frac (11490230783407792200019912471988546763676081) (16228427314479678948767393867544396751562500) := by simp only [q11EdgeS005G028082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16228427314479678948767393867544396751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16228427314479678948767393867544396751562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11490230783407792200019912471988546763676081 : Int) * 1 * (16228427314479678948767393867544396751562500 : Int) = (11490230783407792200019912471988546763676081 : Int) * 16228427314479678948767393867544396751562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P03LogArgument / pow2z q11EdgeS005G028082P03LogK) = N3.frac (11490230783407792200019912471988546763676081) (16228427314479678948767393867544396751562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16228427314479678948767393867544396751562500 : Nat) := by decide +kernel
  have hInt17 : ((778488396157 : Int)-1) * 16228427314479678948767393867544396751562500 < (11490230783407792200019912471988546763676081 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11490230783407792200019912471988546763676081 : Int) * 1099511627776 ≤ (778488396157 : Int) * 16228427314479678948767393867544396751562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082P03LogArgument / pow2z q11EdgeS005G028082P03LogK)) = N3.frac (778488396157) 1099511627776 := root129_rup_cert (778488396157 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P03LogUp = N3.frac (778488396157) (1099511627776) := by simp only [q11EdgeS005G028082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (778488396157 : Int) * 1099511627776 = (778488396157 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082P03LogArgument / pow2z q11EdgeS005G028082P03LogK)) = q11EdgeS005G028082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P03LogY_exact : logCoordinate q11EdgeS005G028082P03LogDown = q11EdgeS005G028082P03LogY := by
  have hBridge1 : q11EdgeS005G028082P03LogDown = N3.frac (194622099039) (274877906944) := by simp only [q11EdgeS005G028082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((194622099039 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80255807905 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082P03LogDown - (1 : Rat)) = N3.frac (-80255807905) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((194622099039 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (469500005983 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P03LogDown + (1 : Rat)) = N3.frac (469500005983) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-80255807905 : Int) * 274877906944 * (469500005983 : Int) = (-80255807905 : Int) * 274877906944 * (469500005983 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082P03LogDown - (1 : Rat)) / (q11EdgeS005G028082P03LogDown + (1 : Rat))) = N3.frac (-80255807905) (469500005983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082P03LogDown = ((q11EdgeS005G028082P03LogDown - (1 : Rat)) / (q11EdgeS005G028082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082P03LogDown = N3.frac (-80255807905) (469500005983) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-80255807905 : Int) * 469500005983 = (-80255807905 : Int) * 469500005983 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082P03LogDown = q11EdgeS005G028082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082P03LogH0 : Rat := ((52032632596412090956833910061664034240727473764155497004524348904910752617146369004860557119014884427217965366028442276 : Rat) / 51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451)
def q11EdgeS005G028082P03LogH1 : Rat := ((79306109138641498227238089966022272193935667165624578997983122712092886905507776196055516077633 : Rat) / 233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659)
def q11EdgeS005G028082P03LogH2 : Rat := ((1082995009000979904818205704308866062148748858168432992832229281966423456 : Rat) / 5301744710387289037681862724351587895994796582301201072502092018396356655)
def q11EdgeS005G028082P03LogH3 : Rat := ((4922297743965332931265484659301978077684831943279 : Rat) / 33672521831140371690132931568434613656892176864053)
def q11EdgeS005G028082P03LogH4 : Rat := ((2482701764120765738160404 : Rat) / 21822595306185666543832611)
def q11EdgeS005G028082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P03LogP1 : Rat := ((6440994702484260489025 : Rat) / 220430255618037035796289)
def q11EdgeS005G028082P03LogP2 : Rat := ((41486412757430307292630416512330732145450625 : Rat) / 48589497591833148182010002263253410760306171521)
def q11EdgeS005G028082P03LogP3 : Rat := ((267213764795684050935870675711860792699479284318880957091491890625 : Rat) / 10710595374519775833700732776467854335343023398588284994953721249285569)
def q11EdgeS005G028082P03LogP4 : Rat := ((1721122443479876152958010451732853186673249245922037911282106903113474373370884312890625 : Rat) / 2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441)
def q11EdgeS005G028082P03LogP5 : Rat := ((11085740540780648340970154696649815936353428040946258584327115156293578397328695135498815805525865173837890625 : Rat) / 520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449)
def q11EdgeS005G028082P03LogP6 : Rat := ((71403196096283157043796560662096643651657139605787839946716751862421193399969993901478614390647755087948517288849422300136962890625 : Rat) / 114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761)
theorem q11EdgeS005G028082P03LogH6_exact : hsum (q11EdgeS005G028082P03LogY ^ 2) 6 0 = q11EdgeS005G028082P03LogH6 := by
  have hBridge1 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge8 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082P03LogH5_exact : hsum (q11EdgeS005G028082P03LogY ^ 2) 5 1 = q11EdgeS005G028082P03LogH5 := by
  have hBridge1 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge8 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6440994702484260489025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 220430255618037035796289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH6)) = q11EdgeS005G028082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 5 0 q11EdgeS005G028082P03LogH6 q11EdgeS005G028082P03LogH5 q11EdgeS005G028082P03LogH6_exact hBridge32
theorem q11EdgeS005G028082P03LogH4_exact : hsum (q11EdgeS005G028082P03LogY ^ 2) 4 2 = q11EdgeS005G028082P03LogH4 := by
  have hBridge1 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge8 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P03LogH4 = N3.frac (2482701764120765738160404) (21822595306185666543832611) := by simp only [q11EdgeS005G028082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2424732811798407393759179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6440994702484260489025 : Int) * (1 : Int) * (2424732811798407393759179 : Int) = (6440994702484260489025 : Int) * 220430255618037035796289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH5) = N3.frac (6440994702484260489025) (2424732811798407393759179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2424732811798407393759179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21822595306185666543832611 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2424732811798407393759179 + (6440994702484260489025 : Int) * 9) * (21822595306185666543832611 : Int) = (2482701764120765738160404 : Int) * 9 * 2424732811798407393759179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH5)) = N3.frac (2482701764120765738160404) (21822595306185666543832611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21822595306185666543832611 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21822595306185666543832611 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2482701764120765738160404 : Int) * 21822595306185666543832611 = (2482701764120765738160404 : Int) * 21822595306185666543832611 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH5)) = q11EdgeS005G028082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 4 1 q11EdgeS005G028082P03LogH5 q11EdgeS005G028082P03LogH4 q11EdgeS005G028082P03LogH5_exact hBridge32
theorem q11EdgeS005G028082P03LogH3_exact : hsum (q11EdgeS005G028082P03LogY ^ 2) 3 3 = q11EdgeS005G028082P03LogH3 := by
  have hBridge1 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge8 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P03LogH3 = N3.frac (4922297743965332931265484659301978077684831943279) (33672521831140371690132931568434613656892176864053) := by simp only [q11EdgeS005G028082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P03LogH4 = N3.frac (2482701764120765738160404) (21822595306185666543832611) := by simp only [q11EdgeS005G028082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21822595306185666543832611 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4810360261591481670018990224062087665270310980579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6440994702484260489025 : Int) * (2482701764120765738160404 : Int) * (4810360261591481670018990224062087665270310980579 : Int) = (15991068910550180178070633605698630344931566100 : Int) * 220430255618037035796289 * 21822595306185666543832611 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH4) = N3.frac (15991068910550180178070633605698630344931566100) (4810360261591481670018990224062087665270310980579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4810360261591481670018990224062087665270310980579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33672521831140371690132931568434613656892176864053 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4810360261591481670018990224062087665270310980579 + (15991068910550180178070633605698630344931566100 : Int) * 7) * (33672521831140371690132931568434613656892176864053 : Int) = (4922297743965332931265484659301978077684831943279 : Int) * 7 * 4810360261591481670018990224062087665270310980579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH4)) = N3.frac (4922297743965332931265484659301978077684831943279) (33672521831140371690132931568434613656892176864053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33672521831140371690132931568434613656892176864053 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33672521831140371690132931568434613656892176864053 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4922297743965332931265484659301978077684831943279 : Int) * 33672521831140371690132931568434613656892176864053 = (4922297743965332931265484659301978077684831943279 : Int) * 33672521831140371690132931568434613656892176864053 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH4)) = q11EdgeS005G028082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 3 2 q11EdgeS005G028082P03LogH4 q11EdgeS005G028082P03LogH3 q11EdgeS005G028082P03LogH4_exact hBridge32
theorem q11EdgeS005G028082P03LogH2_exact : hsum (q11EdgeS005G028082P03LogY ^ 2) 2 4 = q11EdgeS005G028082P03LogH2 := by
  have hBridge1 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge8 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P03LogH2 = N3.frac (1082995009000979904818205704308866062148748858168432992832229281966423456) (5301744710387289037681862724351587895994796582301201072502092018396356655) := by simp only [q11EdgeS005G028082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P03LogH3 = N3.frac (4922297743965332931265484659301978077684831943279) (33672521831140371690132931568434613656892176864053) := by simp only [q11EdgeS005G028082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33672521831140371690132931568434613656892176864053 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1060348942077457807536372544870317579198959316460240214500418403679271331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6440994702484260489025 : Int) * (4922297743965332931265484659301978077684831943279 : Int) * (1060348942077457807536372544870317579198959316460240214500418403679271331 : Int) = (4529213384704419456366631887709696589957908341638555666362175657430425 : Int) * 220430255618037035796289 * 33672521831140371690132931568434613656892176864053 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH3) = N3.frac (4529213384704419456366631887709696589957908341638555666362175657430425) (1060348942077457807536372544870317579198959316460240214500418403679271331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1060348942077457807536372544870317579198959316460240214500418403679271331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5301744710387289037681862724351587895994796582301201072502092018396356655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1060348942077457807536372544870317579198959316460240214500418403679271331 + (4529213384704419456366631887709696589957908341638555666362175657430425 : Int) * 5) * (5301744710387289037681862724351587895994796582301201072502092018396356655 : Int) = (1082995009000979904818205704308866062148748858168432992832229281966423456 : Int) * 5 * 1060348942077457807536372544870317579198959316460240214500418403679271331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH3)) = N3.frac (1082995009000979904818205704308866062148748858168432992832229281966423456) (5301744710387289037681862724351587895994796582301201072502092018396356655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5301744710387289037681862724351587895994796582301201072502092018396356655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5301744710387289037681862724351587895994796582301201072502092018396356655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1082995009000979904818205704308866062148748858168432992832229281966423456 : Int) * 5301744710387289037681862724351587895994796582301201072502092018396356655 = (1082995009000979904818205704308866062148748858168432992832229281966423456 : Int) * 5301744710387289037681862724351587895994796582301201072502092018396356655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH3)) = q11EdgeS005G028082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 2 3 q11EdgeS005G028082P03LogH3 q11EdgeS005G028082P03LogH2 q11EdgeS005G028082P03LogH3_exact hBridge32
theorem q11EdgeS005G028082P03LogH1_exact : hsum (q11EdgeS005G028082P03LogY ^ 2) 1 5 = q11EdgeS005G028082P03LogH1 := by
  have hBridge1 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge8 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P03LogH1 = N3.frac (79306109138641498227238089966022272193935667165624578997983122712092886905507776196055516077633) (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659) := by simp only [q11EdgeS005G028082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P03LogH2 = N3.frac (1082995009000979904818205704308866062148748858168432992832229281966423456) (5301744710387289037681862724351587895994796582301201072502092018396356655) := by simp only [q11EdgeS005G028082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5301744710387289037681862724351587895994796582301201072502092018396356655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6440994702484260489025 : Int) * (1082995009000979904818205704308866062148748858168432992832229281966423456 : Int) * (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 : Int) = (1395113023158441114482595204002209425203870032058161098964589701384375458770102989686558114080 : Int) * 220430255618037035796289 * 5301744710387289037681862724351587895994796582301201072502092018396356655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH2) = N3.frac (1395113023158441114482595204002209425203870032058161098964589701384375458770102989686558114080) (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 + (1395113023158441114482595204002209425203870032058161098964589701384375458770102989686558114080 : Int) * 3) * (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 : Int) = (79306109138641498227238089966022272193935667165624578997983122712092886905507776196055516077633 : Int) * 3 * 233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH2)) = N3.frac (79306109138641498227238089966022272193935667165624578997983122712092886905507776196055516077633) (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (79306109138641498227238089966022272193935667165624578997983122712092886905507776196055516077633 : Int) * 233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 = (79306109138641498227238089966022272193935667165624578997983122712092886905507776196055516077633 : Int) * 233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH2)) = q11EdgeS005G028082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 1 4 q11EdgeS005G028082P03LogH2 q11EdgeS005G028082P03LogH1 q11EdgeS005G028082P03LogH2_exact hBridge32
theorem q11EdgeS005G028082P03LogH0_exact : hsum (q11EdgeS005G028082P03LogY ^ 2) 0 6 = q11EdgeS005G028082P03LogH0 := by
  have hBridge1 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge8 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P03LogH0 = N3.frac (52032632596412090956833910061664034240727473764155497004524348904910752617146369004860557119014884427217965366028442276) (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451) := by simp only [q11EdgeS005G028082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P03LogH1 = N3.frac (79306109138641498227238089966022272193935667165624578997983122712092886905507776196055516077633) (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659) := by simp only [q11EdgeS005G028082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6440994702484260489025 : Int) * (79306109138641498227238089966022272193935667165624578997983122712092886905507776196055516077633 : Int) * (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 : Int) = (510810228836628488753131483019429803237194439909300215668004756369129207383515446792680507020552072192169306444477825 : Int) * 220430255618037035796289 * 233732988346449171338266484286060188306195391400699253697055599032125534340213019619106873890659 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH1) = N3.frac (510810228836628488753131483019429803237194439909300215668004756369129207383515446792680507020552072192169306444477825) (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 + (510810228836628488753131483019429803237194439909300215668004756369129207383515446792680507020552072192169306444477825 : Int) * 1) * (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 : Int) = (52032632596412090956833910061664034240727473764155497004524348904910752617146369004860557119014884427217965366028442276 : Int) * 1 * 51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH1)) = N3.frac (52032632596412090956833910061664034240727473764155497004524348904910752617146369004860557119014884427217965366028442276) (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52032632596412090956833910061664034240727473764155497004524348904910752617146369004860557119014884427217965366028442276 : Int) * 51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 = (52032632596412090956833910061664034240727473764155497004524348904910752617146369004860557119014884427217965366028442276 : Int) * 51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P03LogY ^ 2) * q11EdgeS005G028082P03LogH1)) = q11EdgeS005G028082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 0 5 q11EdgeS005G028082P03LogH1 q11EdgeS005G028082P03LogH0 q11EdgeS005G028082P03LogH1_exact hBridge32
theorem q11EdgeS005G028082P03LogP0_exact : (q11EdgeS005G028082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P03LogP0 := by
  have hBridge1 : q11EdgeS005G028082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082P03LogP1_exact : (q11EdgeS005G028082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P03LogP1 := by
  have hBridge1 : q11EdgeS005G028082P03LogP1 = N3.frac (6440994702484260489025) (220430255618037035796289) := by simp only [q11EdgeS005G028082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge10 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6440994702484260489025 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 1 * 220430255618037035796289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P03LogP0 * (q11EdgeS005G028082P03LogY ^ 2)) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6440994702484260489025 : Int) * 220430255618037035796289 = (6440994702484260489025 : Int) * 220430255618037035796289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P03LogP0 * (q11EdgeS005G028082P03LogY ^ 2)) = q11EdgeS005G028082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 0 q11EdgeS005G028082P03LogP0 q11EdgeS005G028082P03LogP1 q11EdgeS005G028082P03LogP0_exact hBridge19
theorem q11EdgeS005G028082P03LogP2_exact : (q11EdgeS005G028082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P03LogP2 := by
  have hBridge1 : q11EdgeS005G028082P03LogP2 = N3.frac (41486412757430307292630416512330732145450625) (48589497591833148182010002263253410760306171521) := by simp only [q11EdgeS005G028082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P03LogP1 = N3.frac (6440994702484260489025) (220430255618037035796289) := by simp only [q11EdgeS005G028082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge10 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge9.trans hBridge8
  have hInt11 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (48589497591833148182010002263253410760306171521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6440994702484260489025 : Int) * (6440994702484260489025 : Int) * (48589497591833148182010002263253410760306171521 : Int) = (41486412757430307292630416512330732145450625 : Int) * 220430255618037035796289 * 220430255618037035796289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P03LogP1 * (q11EdgeS005G028082P03LogY ^ 2)) = N3.frac (41486412757430307292630416512330732145450625) (48589497591833148182010002263253410760306171521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48589497591833148182010002263253410760306171521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (48589497591833148182010002263253410760306171521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41486412757430307292630416512330732145450625 : Int) * 48589497591833148182010002263253410760306171521 = (41486412757430307292630416512330732145450625 : Int) * 48589497591833148182010002263253410760306171521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P03LogP1 * (q11EdgeS005G028082P03LogY ^ 2)) = q11EdgeS005G028082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 1 q11EdgeS005G028082P03LogP1 q11EdgeS005G028082P03LogP2 q11EdgeS005G028082P03LogP1_exact hBridge19
theorem q11EdgeS005G028082P03LogP3_exact : (q11EdgeS005G028082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P03LogP3 := by
  have hBridge1 : q11EdgeS005G028082P03LogP3 = N3.frac (267213764795684050935870675711860792699479284318880957091491890625) (10710595374519775833700732776467854335343023398588284994953721249285569) := by simp only [q11EdgeS005G028082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P03LogP2 = N3.frac (41486412757430307292630416512330732145450625) (48589497591833148182010002263253410760306171521) := by simp only [q11EdgeS005G028082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge10 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge9.trans hBridge8
  have hInt11 : (48589497591833148182010002263253410760306171521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10710595374519775833700732776467854335343023398588284994953721249285569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41486412757430307292630416512330732145450625 : Int) * (6440994702484260489025 : Int) * (10710595374519775833700732776467854335343023398588284994953721249285569 : Int) = (267213764795684050935870675711860792699479284318880957091491890625 : Int) * 48589497591833148182010002263253410760306171521 * 220430255618037035796289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P03LogP2 * (q11EdgeS005G028082P03LogY ^ 2)) = N3.frac (267213764795684050935870675711860792699479284318880957091491890625) (10710595374519775833700732776467854335343023398588284994953721249285569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10710595374519775833700732776467854335343023398588284994953721249285569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10710595374519775833700732776467854335343023398588284994953721249285569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (267213764795684050935870675711860792699479284318880957091491890625 : Int) * 10710595374519775833700732776467854335343023398588284994953721249285569 = (267213764795684050935870675711860792699479284318880957091491890625 : Int) * 10710595374519775833700732776467854335343023398588284994953721249285569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P03LogP2 * (q11EdgeS005G028082P03LogY ^ 2)) = q11EdgeS005G028082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 2 q11EdgeS005G028082P03LogP2 q11EdgeS005G028082P03LogP3 q11EdgeS005G028082P03LogP2_exact hBridge19
theorem q11EdgeS005G028082P03LogP4_exact : (q11EdgeS005G028082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P03LogP4 := by
  have hBridge1 : q11EdgeS005G028082P03LogP4 = N3.frac (1721122443479876152958010451732853186673249245922037911282106903113474373370884312890625) (2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441) := by simp only [q11EdgeS005G028082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P03LogP3 = N3.frac (267213764795684050935870675711860792699479284318880957091491890625) (10710595374519775833700732776467854335343023398588284994953721249285569) := by simp only [q11EdgeS005G028082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge10 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge9.trans hBridge8
  have hInt11 : (10710595374519775833700732776467854335343023398588284994953721249285569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (267213764795684050935870675711860792699479284318880957091491890625 : Int) * (6440994702484260489025 : Int) * (2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441 : Int) = (1721122443479876152958010451732853186673249245922037911282106903113474373370884312890625 : Int) * 10710595374519775833700732776467854335343023398588284994953721249285569 * 220430255618037035796289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P03LogP3 * (q11EdgeS005G028082P03LogY ^ 2)) = N3.frac (1721122443479876152958010451732853186673249245922037911282106903113474373370884312890625) (2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1721122443479876152958010451732853186673249245922037911282106903113474373370884312890625 : Int) * 2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441 = (1721122443479876152958010451732853186673249245922037911282106903113474373370884312890625 : Int) * 2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P03LogP3 * (q11EdgeS005G028082P03LogY ^ 2)) = q11EdgeS005G028082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 3 q11EdgeS005G028082P03LogP3 q11EdgeS005G028082P03LogP4 q11EdgeS005G028082P03LogP3_exact hBridge19
theorem q11EdgeS005G028082P03LogP5_exact : (q11EdgeS005G028082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P03LogP5 := by
  have hBridge1 : q11EdgeS005G028082P03LogP5 = N3.frac (11085740540780648340970154696649815936353428040946258584327115156293578397328695135498815805525865173837890625) (520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449) := by simp only [q11EdgeS005G028082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P03LogP4 = N3.frac (1721122443479876152958010451732853186673249245922037911282106903113474373370884312890625) (2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441) := by simp only [q11EdgeS005G028082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge10 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge9.trans hBridge8
  have hInt11 : (2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1721122443479876152958010451732853186673249245922037911282106903113474373370884312890625 : Int) * (6440994702484260489025 : Int) * (520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449 : Int) = (11085740540780648340970154696649815936353428040946258584327115156293578397328695135498815805525865173837890625 : Int) * 2360939276226759306447136204909698871779751428289891451485410091233591255961747672920271453441 * 220430255618037035796289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P03LogP4 * (q11EdgeS005G028082P03LogY ^ 2)) = N3.frac (11085740540780648340970154696649815936353428040946258584327115156293578397328695135498815805525865173837890625) (520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11085740540780648340970154696649815936353428040946258584327115156293578397328695135498815805525865173837890625 : Int) * 520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449 = (11085740540780648340970154696649815936353428040946258584327115156293578397328695135498815805525865173837890625 : Int) * 520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P03LogP4 * (q11EdgeS005G028082P03LogY ^ 2)) = q11EdgeS005G028082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 4 q11EdgeS005G028082P03LogP4 q11EdgeS005G028082P03LogP5 q11EdgeS005G028082P03LogP4_exact hBridge19
theorem q11EdgeS005G028082P03LogP6_exact : (q11EdgeS005G028082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P03LogP6 := by
  have hBridge1 : q11EdgeS005G028082P03LogP6 = N3.frac (71403196096283157043796560662096643651657139605787839946716751862421193399969993901478614390647755087948517288849422300136962890625) (114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761) := by simp only [q11EdgeS005G028082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P03LogP5 = N3.frac (11085740540780648340970154696649815936353428040946258584327115156293578397328695135498815805525865173837890625) (520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449) := by simp only [q11EdgeS005G028082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge10 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge9.trans hBridge8
  have hInt11 : (520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11085740540780648340970154696649815936353428040946258584327115156293578397328695135498815805525865173837890625 : Int) * (6440994702484260489025 : Int) * (114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761 : Int) = (71403196096283157043796560662096643651657139605787839946716751862421193399969993901478614390647755087948517288849422300136962890625 : Int) * 520422448157327903717987662410551559974649286103496937261175193419612357674372258162301783959538710656826222824080449 * 220430255618037035796289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P03LogP5 * (q11EdgeS005G028082P03LogY ^ 2)) = N3.frac (71403196096283157043796560662096643651657139605787839946716751862421193399969993901478614390647755087948517288849422300136962890625) (114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (71403196096283157043796560662096643651657139605787839946716751862421193399969993901478614390647755087948517288849422300136962890625 : Int) * 114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761 = (71403196096283157043796560662096643651657139605787839946716751862421193399969993901478614390647755087948517288849422300136962890625 : Int) * 114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P03LogP5 * (q11EdgeS005G028082P03LogY ^ 2)) = q11EdgeS005G028082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03LogY ^ 2) 5 q11EdgeS005G028082P03LogP5 q11EdgeS005G028082P03LogP6 q11EdgeS005G028082P03LogP5_exact hBridge19
def q11EdgeS005G028082P03LogPositive : QI := ⟨((-379625410907 : Rat) / 1099511627776), ((-379625410423 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P03LogPositive_exact : logPos q11EdgeS005G028082P03LogArgument q11EdgeS005G028082P03LogK = q11EdgeS005G028082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082P03LogArgument q11EdgeS005G028082P03LogK q11EdgeS005G028082P03LogDown q11EdgeS005G028082P03LogUp q11EdgeS005G028082P03LogY q11EdgeS005G028082P03LogH0 q11EdgeS005G028082P03LogP6 q11EdgeS005G028082P03LogPositive
    q11EdgeS005G028082P03LogDown_exact q11EdgeS005G028082P03LogUp_exact q11EdgeS005G028082P03LogY_exact q11EdgeS005G028082P03LogH0_exact q11EdgeS005G028082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P03LogDown = N3.frac (194622099039) (274877906944) := by simp only [q11EdgeS005G028082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P03LogUp = N3.frac (778488396157) (1099511627776) := by simp only [q11EdgeS005G028082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P03LogY = N3.frac (-80255807905) (469500005983) := by simp only [q11EdgeS005G028082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082P03LogH0 = N3.frac (52032632596412090956833910061664034240727473764155497004524348904910752617146369004860557119014884427217965366028442276) (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451) := by simp only [q11EdgeS005G028082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P03LogP6 = N3.frac (71403196096283157043796560662096643651657139605787839946716751862421193399969993901478614390647755087948517288849422300136962890625) (114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761) := by simp only [q11EdgeS005G028082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (194622099039 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (469500005983 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-80255807905 : Int) * 1 < (0 : Int) * 469500005983 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G028082P03LogY) = N3.frac (80255807905) (469500005983) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-80255807905) (469500005983))
  have hInt18 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-80255807905 : Int) * (52032632596412090956833910061664034240727473764155497004524348904910752617146369004860557119014884427217965366028442276 : Int) * (24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333 : Int) = (-4175920966449090164051049932898955436671166661871990842144909061607714473210675000122334883454938787426580981980921676069036991780 : Int) * 469500005983 * 51521822367575462468080778578644604437490279324246196788856344148541623409762853558067876611994332355025796059583964451 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogH0) = N3.frac (-4175920966449090164051049932898955436671166661871990842144909061607714473210675000122334883454938787426580981980921676069036991780) (24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-4175920966449090164051049932898955436671166661871990842144909061607714473210675000122334883454938787426580981980921676069036991780 : Int) * (24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333 : Int) = (-8351841932898180328102099865797910873342333323743981684289818123215428946421350000244669766909877574853161963961843352138073983560 : Int) * 1 * 24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogH0)) = N3.frac (-8351841932898180328102099865797910873342333323743981684289818123215428946421350000244669766909877574853161963961843352138073983560) (24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (53859563299754267009226697220770720710271024185409541828933490157802049495850082919180065783299354894693843530090085855909464983170648734585779924452063 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (80255807905 : Int) * (71403196096283157043796560662096643651657139605787839946716751862421193399969993901478614390647755087948517288849422300136962890625 : Int) * (53859563299754267009226697220770720710271024185409541828933490157802049495850082919180065783299354894693843530090085855909464983170648734585779924452063 : Int) = (5730521189706346936193884444396907847452633131123876308948585072916026285708845663321089172001394860857882584063470634590015348940113525390625 : Int) * 469500005983 * 114716853276684417156174290469392845222350652225954397361125305103704683834685749810980244226207782085820411737223775148241998447792911653761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) = N3.frac (5730521189706346936193884444396907847452633131123876308948585072916026285708845663321089172001394860857882584063470634590015348940113525390625) (53859563299754267009226697220770720710271024185409541828933490157802049495850082919180065783299354894693843530090085855909464983170648734585779924452063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (469500005983 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-80255807905 : Int) * (-80255807905 : Int) * (220430255618037035796289 : Int) = (6440994702484260489025 : Int) * 469500005983 * 469500005983 := by decide +kernel
  have hBridge37 : (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) = N3.frac (6440994702484260489025) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G028082P03LogY ^ 2) = (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogY) := pow_two q11EdgeS005G028082P03LogY
  have hBridge39 : (q11EdgeS005G028082P03LogY ^ 2) = N3.frac (6440994702484260489025) (220430255618037035796289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 220430255618037035796289 - (6440994702484260489025 : Int) * 1) * (220430255618037035796289 : Int) = (213989260915552775307264 : Int) * 1 * 220430255618037035796289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2)) = N3.frac (213989260915552775307264) (220430255618037035796289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (53859563299754267009226697220770720710271024185409541828933490157802049495850082919180065783299354894693843530090085855909464983170648734585779924452063 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (220430255618037035796289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (52285781329946277690515615672024791924780469945993477020462215390792664601476348107971687055954084218138395954444049361906856957297023897971290577829888 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (213989260915552775307264 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (5730521189706346936193884444396907847452633131123876308948585072916026285708845663321089172001394860857882584063470634590015348940113525390625 : Int) * 220430255618037035796289 * (52285781329946277690515615672024791924780469945993477020462215390792664601476348107971687055954084218138395954444049361906856957297023897971290577829888 : Int) = (5730521189706346936193884444396907847452633131123876308948585072916026285708845663321089172001394860857882584063470634590015348940113525390625 : Int) * 53859563299754267009226697220770720710271024185409541828933490157802049495850082919180065783299354894693843530090085855909464983170648734585779924452063 * (213989260915552775307264 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) / ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2))) = N3.frac (5730521189706346936193884444396907847452633131123876308948585072916026285708845663321089172001394860857882584063470634590015348940113525390625) (52285781329946277690515615672024791924780469945993477020462215390792664601476348107971687055954084218138395954444049361906856957297023897971290577829888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (52285781329946277690515615672024791924780469945993477020462215390792664601476348107971687055954084218138395954444049361906856957297023897971290577829888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (26142890664973138845257807836012395962390234972996738510231107695396332300738174053985843527977042109069197977222024680953428478648511948985645288914944 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (5730521189706346936193884444396907847452633131123876308948585072916026285708845663321089172001394860857882584063470634590015348940113525390625 : Int) * (26142890664973138845257807836012395962390234972996738510231107695396332300738174053985843527977042109069197977222024680953428478648511948985645288914944 : Int) = (5730521189706346936193884444396907847452633131123876308948585072916026285708845663321089172001394860857882584063470634590015348940113525390625 : Int) * 1 * 52285781329946277690515615672024791924780469945993477020462215390792664601476348107971687055954084218138395954444049361906856957297023897971290577829888 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) / ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2)))) = N3.frac (5730521189706346936193884444396907847452633131123876308948585072916026285708845663321089172001394860857882584063470634590015348940113525390625) (26142890664973138845257807836012395962390234972996738510231107695396332300738174053985843527977042109069197977222024680953428478648511948985645288914944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G028082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G028082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G028082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G028082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((778488396157 : Int) * 274877906944 - (194622099039 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G028082P03LogUp - q11EdgeS005G028082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (778488396156 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (194622099039 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (778488396156 : Int) = (1 : Int) * 1099511627776 * (194622099039 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P03LogUp - q11EdgeS005G028082P03LogDown) / q11EdgeS005G028082P03LogDown) = N3.frac (1) (778488396156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (26142890664973138845257807836012395962390234972996738510231107695396332300738174053985843527977042109069197977222024680953428478648511948985645288914944 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-8351841932898180328102099865797910873342333323743981684289818123215428946421350000244669766909877574853161963961843352138073983560 : Int) * 26142890664973138845257807836012395962390234972996738510231107695396332300738174053985843527977042109069197977222024680953428478648511948985645288914944 - (5730521189706346936193884444396907847452633131123876308948585072916026285708845663321089172001394860857882584063470634590015348940113525390625 : Int) * 24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333) * (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Int) = (-99289137979947028883971966644938770728635327270706250897371880104492554470081228324820389748136700862101039978060086421883927115342625513619890083995755 : Int) * 24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333 * 26142890664973138845257807836012395962390234972996738510231107695396332300738174053985843527977042109069197977222024680953428478648511948985645288914944 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) / ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2))))) = N3.frac (-99289137979947028883971966644938770728635327270706250897371880104492554470081228324820389748136700862101039978060086421883927115342625513619890083995755) (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G028082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-99289137979947028883971966644938770728635327270706250897371880104492554470081228324820389748136700862101039978060086421883927115342625513619890083995755 : Int) * 1 + (0 : Int) * 287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384) * (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Int) = (-99289137979947028883971966644938770728635327270706250897371880104492554470081228324820389748136700862101039978060086421883927115342625513619890083995755 : Int) * 287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) / ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2))))) + ((q11EdgeS005G028082P03LogK : Rat) * L2.lo)) = N3.frac (-99289137979947028883971966644938770728635327270706250897371880104492554470081228324820389748136700862101039978060086421883927115342625513619890083995755) (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (26142890664973138845257807836012395962390234972996738510231107695396332300738174053985843527977042109069197977222024680953428478648511948985645288914944 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (95857265771568175765945295398712118528764194900988041204180728216453218436039971531281426269249154399920392583147423830162571088377877146280699392688128 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-8351841932898180328102099865797910873342333323743981684289818123215428946421350000244669766909877574853161963961843352138073983560 : Int) * 26142890664973138845257807836012395962390234972996738510231107695396332300738174053985843527977042109069197977222024680953428478648511948985645288914944 + (5730521189706346936193884444396907847452633131123876308948585072916026285708845663321089172001394860857882584063470634590015348940113525390625 : Int) * 24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333) * (95857265771568175765945295398712118528764194900988041204180728216453218436039971531281426269249154399920392583147423830162571088377877146280699392688128 : Int) = (-33096379284625187570144111349557770983967784875582774004215533769207894288642883346408595051690913026023451013062223190829191051454095945645797508467335 : Int) * 24189495909831742853967917489200940019432354492237930589333048965467799231608192606124020907251444810246701730094009134235359310333 * 26142890664973138845257807836012395962390234972996738510231107695396332300738174053985843527977042109069197977222024680953428478648511948985645288914944 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) / ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2))))) = N3.frac (-33096379284625187570144111349557770983967784875582774004215533769207894288642883346408595051690913026023451013062223190829191051454095945645797508467335) (95857265771568175765945295398712118528764194900988041204180728216453218436039971531281426269249154399920392583147423830162571088377877146280699392688128) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (95857265771568175765945295398712118528764194900988041204180728216453218436039971531281426269249154399920392583147423830162571088377877146280699392688128 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (778488396156 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-33096379284625187570144111349557770983967784875582774004215533769207894288642883346408595051690913026023451013062223190829191051454095945645797508467335 : Int) * 778488396156 + (1 : Int) * 95857265771568175765945295398712118528764194900988041204180728216453218436039971531281426269249154399920392583147423830162571088377877146280699392688128) * (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Int) = (-99289137853506165043447611913844961273861240953660607996545479182354692815231224862191647851147506441211098977999972649384922885074941553542941503643541 : Int) * 95857265771568175765945295398712118528764194900988041204180728216453218436039971531281426269249154399920392583147423830162571088377877146280699392688128 * 778488396156 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) / ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2))))) + ((q11EdgeS005G028082P03LogUp - q11EdgeS005G028082P03LogDown) / q11EdgeS005G028082P03LogDown)) = N3.frac (-99289137853506165043447611913844961273861240953660607996545479182354692815231224862191647851147506441211098977999972649384922885074941553542941503643541) (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G028082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-99289137853506165043447611913844961273861240953660607996545479182354692815231224862191647851147506441211098977999972649384922885074941553542941503643541 : Int) * 1 + (0 : Int) * 287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384) * (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Int) = (-99289137853506165043447611913844961273861240953660607996545479182354692815231224862191647851147506441211098977999972649384922885074941553542941503643541 : Int) * 287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) / ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2))))) + ((q11EdgeS005G028082P03LogUp - q11EdgeS005G028082P03LogDown) / q11EdgeS005G028082P03LogDown)) + ((q11EdgeS005G028082P03LogK : Rat) * L2.hi)) = N3.frac (-99289137853506165043447611913844961273861240953660607996545479182354692815231224862191647851147506441211098977999972649384922885074941553542941503643541) (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Nat) := by decide +kernel
  have hInt114 : (-379625410907 : Int) * 287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 ≤ (-99289137979947028883971966644938770728635327270706250897371880104492554470081228324820389748136700862101039978060086421883927115342625513619890083995755 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-99289137979947028883971966644938770728635327270706250897371880104492554470081228324820389748136700862101039978060086421883927115342625513619890083995755 : Int) * 1099511627776 < ((-379625410907 : Int)+1) * 287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) / ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2))))) + ((q11EdgeS005G028082P03LogK : Rat) * L2.lo))) = N3.frac (-379625410907) 1099511627776 := root129_rdn_cert (-379625410907 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 : Nat) := by decide +kernel
  have hInt118 : ((-379625410423 : Int)-1) * 287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 < (-99289137853506165043447611913844961273861240953660607996545479182354692815231224862191647851147506441211098977999972649384922885074941553542941503643541 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-99289137853506165043447611913844961273861240953660607996545479182354692815231224862191647851147506441211098977999972649384922885074941553542941503643541 : Int) * 1099511627776 ≤ (-379625410423 : Int) * 287571797314704527297835886196136355586292584702964123612542184649359655308119914593844278807747463199761177749442271490487713265133631438842098178064384 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) / ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2))))) + ((q11EdgeS005G028082P03LogUp - q11EdgeS005G028082P03LogDown) / q11EdgeS005G028082P03LogDown)) + ((q11EdgeS005G028082P03LogK : Rat) * L2.hi))) = N3.frac (-379625410423) 1099511627776 := root129_rup_cert (-379625410423 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G028082P03LogPositive.lo = N3.frac (-379625410907) (1099511627776) := by simp only [q11EdgeS005G028082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G028082P03LogPositive.hi = N3.frac (-379625410423) (1099511627776) := by simp only [q11EdgeS005G028082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-379625410907 : Int) * 1099511627776 = (-379625410907 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) / ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2))))) + ((q11EdgeS005G028082P03LogK : Rat) * L2.lo))) = q11EdgeS005G028082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-379625410423 : Int) * 1099511627776 = (-379625410423 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G028082P03LogY * q11EdgeS005G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P03LogY) * q11EdgeS005G028082P03LogP6) / ((1 : Rat) - (q11EdgeS005G028082P03LogY ^ 2))))) + ((q11EdgeS005G028082P03LogUp - q11EdgeS005G028082P03LogDown) / q11EdgeS005G028082P03LogDown)) + ((q11EdgeS005G028082P03LogK : Rat) * L2.hi))) = q11EdgeS005G028082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G028082P03LogValue : QI := ⟨((-379625410907 : Rat) / 1099511627776), ((-379625410423 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P03LogValue_exact : logI q11EdgeS005G028082P03LogArgument = q11EdgeS005G028082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082P03LogArgument q11EdgeS005G028082P03LogK q11EdgeS005G028082P03LogPositive q11EdgeS005G028082P03LogValue q11EdgeS005G028082P03LogK_exact q11EdgeS005G028082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P03LogArgument = N3.frac (11490230783407792200019912471988546763676081) (16228427314479678948767393867544396751562500) := by simp only [q11EdgeS005G028082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (16228427314479678948767393867544396751562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 16228427314479678948767393867544396751562500 < (11490230783407792200019912471988546763676081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P03LogPositive.lo = N3.frac (-379625410907) (1099511627776) := by simp only [q11EdgeS005G028082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082P03LogPositive.hi = N3.frac (-379625410423) (1099511627776) := by simp only [q11EdgeS005G028082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082P03LogValue.lo = N3.frac (-379625410907) (1099511627776) := by simp only [q11EdgeS005G028082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082P03LogValue.hi = N3.frac (-379625410423) (1099511627776) := by simp only [q11EdgeS005G028082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-379625410907 : Int) * 1099511627776 = (-379625410907 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P03LogPositive.lo = q11EdgeS005G028082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-379625410423 : Int) * 1099511627776 = (-379625410423 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082P03LogPositive.hi = q11EdgeS005G028082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082P03AtanMagnitude : Rat := ((2323918663412579982009 : Rat) / 2467718142181250000000)
def q11EdgeS005G028082P03AtanReduced : Rat := ((2323918663412579982009 : Rat) / 2467718142181250000000)
def q11EdgeS005G028082P03AtanRatio : Rat := ((1892520227106569928036 : Rat) / 16842628558962739946027)
def q11EdgeS005G028082P03AtanDown : Rat := ((123546511057 : Rat) / 1099511627776)
def q11EdgeS005G028082P03AtanUp : Rat := ((61773255529 : Rat) / 549755813888)
def q11EdgeS005G028082P03AtanIndex : Nat := 3
theorem q11EdgeS005G028082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082P03AtanArgument = q11EdgeS005G028082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082P03AtanArgument = N3.frac (-2323918663412579982009) (2467718142181250000000) := by simp only [q11EdgeS005G028082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2467718142181250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2323918663412579982009 : Int) * 1 < (0 : Int) * 2467718142181250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G028082P03AtanArgument) = N3.frac (2323918663412579982009) (2467718142181250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2323918663412579982009) (2467718142181250000000))
  have hBridge8 : q11EdgeS005G028082P03AtanMagnitude = N3.frac (2323918663412579982009) (2467718142181250000000) := by simp only [q11EdgeS005G028082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2467718142181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2467718142181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2323918663412579982009 : Int) * 2467718142181250000000 = (2323918663412579982009 : Int) * 2467718142181250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G028082P03AtanArgument) = q11EdgeS005G028082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G028082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082P03AtanMagnitude = q11EdgeS005G028082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G028082P03AtanMagnitude = N3.frac (2323918663412579982009) (2467718142181250000000) := by simp only [q11EdgeS005G028082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2467718142181250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2323918663412579982009 : Int) * 1 ≤ (1 : Int) * 2467718142181250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082P03AtanReduced = N3.frac (2323918663412579982009) (2467718142181250000000) := by simp only [q11EdgeS005G028082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2467718142181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2467718142181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2323918663412579982009 : Int) * 2467718142181250000000 = (2323918663412579982009 : Int) * 2467718142181250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082P03AtanMagnitude = q11EdgeS005G028082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082P03AtanIndex_exact : atIdx q11EdgeS005G028082P03AtanReduced = q11EdgeS005G028082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G028082P03AtanReduced = N3.frac (2323918663412579982009) (2467718142181250000000) := by simp only [q11EdgeS005G028082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2467718142181250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2467718142181250000000 ≤ (2323918663412579982009 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2467718142181250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2467718142181250000000 ≤ (2323918663412579982009 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (2467718142181250000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 2467718142181250000000 ≤ (2323918663412579982009 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G028082P03AtanIndex]
theorem q11EdgeS005G028082P03AtanRatio_exact : (q11EdgeS005G028082P03AtanReduced - (q11EdgeS005G028082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082P03AtanReduced * ((q11EdgeS005G028082P03AtanIndex : Rat) / 4)) = q11EdgeS005G028082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G028082P03AtanReduced = N3.frac (2323918663412579982009) (2467718142181250000000) := by simp only [q11EdgeS005G028082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G028082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G028082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G028082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2467718142181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2467718142181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2323918663412579982009 : Int) * 4 - (3 : Int) * 2467718142181250000000) * (2467718142181250000000 : Int) = (473130056776642482009 : Int) * 2467718142181250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P03AtanReduced - ((q11EdgeS005G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (473130056776642482009) (2467718142181250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2467718142181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2323918663412579982009 : Int) * (3 : Int) * (9870872568725000000000 : Int) = (6971755990237739946027 : Int) * 2467718142181250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P03AtanReduced * ((q11EdgeS005G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (6971755990237739946027) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9870872568725000000000 + (6971755990237739946027 : Int) * 1) * (9870872568725000000000 : Int) = (16842628558962739946027 : Int) * 1 * 9870872568725000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082P03AtanReduced * ((q11EdgeS005G028082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16842628558962739946027) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2467718142181250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16842628558962739946027 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16842628558962739946027 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (473130056776642482009 : Int) * 9870872568725000000000 * (16842628558962739946027 : Int) = (1892520227106569928036 : Int) * 2467718142181250000000 * (16842628558962739946027 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082P03AtanReduced - ((q11EdgeS005G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P03AtanReduced * ((q11EdgeS005G028082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1892520227106569928036) (16842628558962739946027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082P03AtanRatio = N3.frac (1892520227106569928036) (16842628558962739946027) := by simp only [q11EdgeS005G028082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (16842628558962739946027 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (16842628558962739946027 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1892520227106569928036 : Int) * 16842628558962739946027 = (1892520227106569928036 : Int) * 16842628558962739946027 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082P03AtanReduced - ((q11EdgeS005G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P03AtanReduced * ((q11EdgeS005G028082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082P03AtanDown_exact : rdn q11EdgeS005G028082P03AtanRatio = q11EdgeS005G028082P03AtanDown := by
  have hBridge1 : q11EdgeS005G028082P03AtanRatio = N3.frac (1892520227106569928036) (16842628558962739946027) := by simp only [q11EdgeS005G028082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (16842628558962739946027 : Nat) := by decide +kernel
  have hInt3 : (123546511057 : Int) * 16842628558962739946027 ≤ (1892520227106569928036 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1892520227106569928036 : Int) * 1099511627776 < ((123546511057 : Int)+1) * 16842628558962739946027 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082P03AtanRatio) = N3.frac (123546511057) 1099511627776 := root129_rdn_cert (123546511057 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (123546511057 : Int) * 1099511627776 = (123546511057 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082P03AtanRatio) = q11EdgeS005G028082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082P03AtanUp_exact : rup q11EdgeS005G028082P03AtanRatio = q11EdgeS005G028082P03AtanUp := by
  have hBridge1 : q11EdgeS005G028082P03AtanRatio = N3.frac (1892520227106569928036) (16842628558962739946027) := by simp only [q11EdgeS005G028082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (16842628558962739946027 : Nat) := by decide +kernel
  have hInt3 : ((123546511058 : Int)-1) * 16842628558962739946027 < (1892520227106569928036 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1892520227106569928036 : Int) * 1099511627776 ≤ (123546511058 : Int) * 16842628558962739946027 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082P03AtanRatio) = N3.frac (123546511058) 1099511627776 := root129_rup_cert (123546511058 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P03AtanUp = N3.frac (61773255529) (549755813888) := by simp only [q11EdgeS005G028082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (123546511058 : Int) * 549755813888 = (61773255529 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082P03AtanRatio) = q11EdgeS005G028082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082P03AtanH0 : Rat := ((8910121908492643234189288284029291884846256999051460245254244092757183194719104885938606860233774392185407781852185759839333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G028082P03AtanH1 : Rat := ((2448542631943027455911638504381790662366058760955437197176124366794525431925151789641636151931053243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G028082P03AtanH2 : Rat := ((1213489883021785344705805125691525756593083299329250446291260860704287602213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G028082P03AtanH3 : Rat := ((143282479747590670957130190541806729180132023402239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G028082P03AtanH4 : Rat := ((13160810352211704112452695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G028082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P03AtanP1 : Rat := ((15263740394357423257249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G028082P03AtanP2 : Rat := ((232981770826338506854980980617034484831048001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G028082P03AtanP3 : Rat := ((3556173266510906929608409045386342727578732237639924251963690209249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G028082P03AtanP4 : Rat := ((54280505537376516575296532272304221947934374364285172571273676114758765643173747966096001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G028082P03AtanP5 : Rat := ((828523544996995727931655717841358284936248697284542999283986624215655060638837856328532666405653815495653161249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G028082P03AtanP6 : Rat := ((12646368301446853885236162082712877133936494516820303349695474053580675090236856004449956632367417767444632192654098014400381405144001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G028082P03AtanH6_exact : hsum (-q11EdgeS005G028082P03AtanDown ^ 2) 6 0 = q11EdgeS005G028082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge8 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (-15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082P03AtanH5_exact : hsum (-q11EdgeS005G028082P03AtanDown ^ 2) 5 1 = q11EdgeS005G028082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge8 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (-15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-15263740394357423257249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH6)) = q11EdgeS005G028082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P03AtanDown ^ 2) 5 0 q11EdgeS005G028082P03AtanH6 q11EdgeS005G028082P03AtanH5 q11EdgeS005G028082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_21afa76198ebe674 : q11EdgeS005G028082P03AtanH4 = N3.frac (13160810352211704112452695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanH4_exact : hsum (-q11EdgeS005G028082P03AtanDown ^ 2) 4 2 = q11EdgeS005G028082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge8 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (-15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P03AtanH4 = N3.frac (13160810352211704112452695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_21afa76198ebe674
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15263740394357423257249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15263740394357423257249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH5) = N3.frac (-15263740394357423257249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15263740394357423257249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13160810352211704112452695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH5)) = N3.frac (13160810352211704112452695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13160810352211704112452695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13160810352211704112452695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH5)) = q11EdgeS005G028082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P03AtanDown ^ 2) 4 1 q11EdgeS005G028082P03AtanH5 q11EdgeS005G028082P03AtanH4 q11EdgeS005G028082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_870a693fddec69a4 : q11EdgeS005G028082P03AtanH3 = N3.frac (143282479747590670957130190541806729180132023402239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanH3_exact : hsum (-q11EdgeS005G028082P03AtanDown ^ 2) 3 3 = q11EdgeS005G028082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge8 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (-15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P03AtanH3 = N3.frac (143282479747590670957130190541806729180132023402239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_870a693fddec69a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P03AtanH4 = N3.frac (13160810352211704112452695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_21afa76198ebe674
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15263740394357423257249 : Int) * (13160810352211704112452695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-200883192595531135004943985300755680829328336055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH4) = N3.frac (-200883192595531135004943985300755680829328336055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-200883192595531135004943985300755680829328336055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143282479747590670957130190541806729180132023402239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH4)) = N3.frac (143282479747590670957130190541806729180132023402239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143282479747590670957130190541806729180132023402239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143282479747590670957130190541806729180132023402239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH4)) = q11EdgeS005G028082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P03AtanDown ^ 2) 3 2 q11EdgeS005G028082P03AtanH4 q11EdgeS005G028082P03AtanH3 q11EdgeS005G028082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a75486b35d6e6309 : q11EdgeS005G028082P03AtanH2 = N3.frac (1213489883021785344705805125691525756593083299329250446291260860704287602213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanH2_exact : hsum (-q11EdgeS005G028082P03AtanDown ^ 2) 2 4 = q11EdgeS005G028082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge8 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (-15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P03AtanH2 = N3.frac (1213489883021785344705805125691525756593083299329250446291260860704287602213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a75486b35d6e6309
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P03AtanH3 = N3.frac (143282479747590670957130190541806729180132023402239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_870a693fddec69a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15263740394357423257249 : Int) * (143282479747590670957130190541806729180132023402239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2187026573926999139084008464663354975072608241110698337402447358299580511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH3) = N3.frac (-2187026573926999139084008464663354975072608241110698337402447358299580511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2187026573926999139084008464663354975072608241110698337402447358299580511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213489883021785344705805125691525756593083299329250446291260860704287602213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH3)) = N3.frac (1213489883021785344705805125691525756593083299329250446291260860704287602213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213489883021785344705805125691525756593083299329250446291260860704287602213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213489883021785344705805125691525756593083299329250446291260860704287602213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH3)) = q11EdgeS005G028082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P03AtanDown ^ 2) 2 3 q11EdgeS005G028082P03AtanH3 q11EdgeS005G028082P03AtanH2 q11EdgeS005G028082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bebfba262f3ed3ec : q11EdgeS005G028082P03AtanH1 = N3.frac (2448542631943027455911638504381790662366058760955437197176124366794525431925151789641636151931053243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanH1_exact : hsum (-q11EdgeS005G028082P03AtanDown ^ 2) 1 5 = q11EdgeS005G028082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge8 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (-15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P03AtanH1 = N3.frac (2448542631943027455911638504381790662366058760955437197176124366794525431925151789641636151931053243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bebfba262f3ed3ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P03AtanH2 = N3.frac (1213489883021785344705805125691525756593083299329250446291260860704287602213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a75486b35d6e6309
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15263740394357423257249 : Int) * (1213489883021785344705805125691525756593083299329250446291260860704287602213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18522394545623689254611566244042030000064962366496752112708690240138351351488045634885058480692037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH2) = N3.frac (-18522394545623689254611566244042030000064962366496752112708690240138351351488045634885058480692037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18522394545623689254611566244042030000064962366496752112708690240138351351488045634885058480692037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448542631943027455911638504381790662366058760955437197176124366794525431925151789641636151931053243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH2)) = N3.frac (2448542631943027455911638504381790662366058760955437197176124366794525431925151789641636151931053243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448542631943027455911638504381790662366058760955437197176124366794525431925151789641636151931053243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448542631943027455911638504381790662366058760955437197176124366794525431925151789641636151931053243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH2)) = q11EdgeS005G028082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P03AtanDown ^ 2) 1 4 q11EdgeS005G028082P03AtanH2 q11EdgeS005G028082P03AtanH1 q11EdgeS005G028082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6995e1681d7746ec : q11EdgeS005G028082P03AtanH0 = N3.frac (8910121908492643234189288284029291884846256999051460245254244092757183194719104885938606860233774392185407781852185759839333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanH0_exact : hsum (-q11EdgeS005G028082P03AtanDown ^ 2) 0 6 = q11EdgeS005G028082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge8 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (-15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P03AtanH0 = N3.frac (8910121908492643234189288284029291884846256999051460245254244092757183194719104885938606860233774392185407781852185759839333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6995e1681d7746ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P03AtanH1 = N3.frac (2448542631943027455911638504381790662366058760955437197176124366794525431925151789641636151931053243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bebfba262f3ed3ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15263740394357423257249 : Int) * (2448542631943027455911638504381790662366058760955437197176124366794525431925151789641636151931053243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-37373919078495028968471646961144259706173573101799226703990577656160815569249853453114288881903193739996709033384304708507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH1) = N3.frac (-37373919078495028968471646961144259706173573101799226703990577656160815569249853453114288881903193739996709033384304708507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-37373919078495028968471646961144259706173573101799226703990577656160815569249853453114288881903193739996709033384304708507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8910121908492643234189288284029291884846256999051460245254244092757183194719104885938606860233774392185407781852185759839333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH1)) = N3.frac (8910121908492643234189288284029291884846256999051460245254244092757183194719104885938606860233774392185407781852185759839333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8910121908492643234189288284029291884846256999051460245254244092757183194719104885938606860233774392185407781852185759839333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8910121908492643234189288284029291884846256999051460245254244092757183194719104885938606860233774392185407781852185759839333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P03AtanDown ^ 2)) * q11EdgeS005G028082P03AtanH1)) = q11EdgeS005G028082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P03AtanDown ^ 2) 0 5 q11EdgeS005G028082P03AtanH1 q11EdgeS005G028082P03AtanH0 q11EdgeS005G028082P03AtanH1_exact hBridge33
theorem q11EdgeS005G028082P03AtanP0_exact : (q11EdgeS005G028082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G028082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_376ca65f42e8a661 : q11EdgeS005G028082P03AtanP1 = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanP1_exact : (q11EdgeS005G028082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G028082P03AtanP1 = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_376ca65f42e8a661
  have hBridge2 : q11EdgeS005G028082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge10 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15263740394357423257249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P03AtanP0 * (q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15263740394357423257249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15263740394357423257249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P03AtanP0 * (q11EdgeS005G028082P03AtanDown ^ 2)) = q11EdgeS005G028082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03AtanDown ^ 2) 0 q11EdgeS005G028082P03AtanP0 q11EdgeS005G028082P03AtanP1 q11EdgeS005G028082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c5ffcf995eacf447 : q11EdgeS005G028082P03AtanP2 = N3.frac (232981770826338506854980980617034484831048001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanP2_exact : (q11EdgeS005G028082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G028082P03AtanP2 = N3.frac (232981770826338506854980980617034484831048001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5ffcf995eacf447
  have hBridge2 : q11EdgeS005G028082P03AtanP1 = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_376ca65f42e8a661
  have hBridge3 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge10 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15263740394357423257249 : Int) * (15263740394357423257249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (232981770826338506854980980617034484831048001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P03AtanP1 * (q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (232981770826338506854980980617034484831048001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232981770826338506854980980617034484831048001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (232981770826338506854980980617034484831048001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P03AtanP1 * (q11EdgeS005G028082P03AtanDown ^ 2)) = q11EdgeS005G028082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03AtanDown ^ 2) 1 q11EdgeS005G028082P03AtanP1 q11EdgeS005G028082P03AtanP2 q11EdgeS005G028082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_501b7ba16d2c3614 : q11EdgeS005G028082P03AtanP3 = N3.frac (3556173266510906929608409045386342727578732237639924251963690209249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanP3_exact : (q11EdgeS005G028082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G028082P03AtanP3 = N3.frac (3556173266510906929608409045386342727578732237639924251963690209249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_501b7ba16d2c3614
  have hBridge2 : q11EdgeS005G028082P03AtanP2 = N3.frac (232981770826338506854980980617034484831048001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5ffcf995eacf447
  have hBridge3 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge10 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232981770826338506854980980617034484831048001 : Int) * (15263740394357423257249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3556173266510906929608409045386342727578732237639924251963690209249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P03AtanP2 * (q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (3556173266510906929608409045386342727578732237639924251963690209249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3556173266510906929608409045386342727578732237639924251963690209249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3556173266510906929608409045386342727578732237639924251963690209249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P03AtanP2 * (q11EdgeS005G028082P03AtanDown ^ 2)) = q11EdgeS005G028082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03AtanDown ^ 2) 2 q11EdgeS005G028082P03AtanP2 q11EdgeS005G028082P03AtanP3 q11EdgeS005G028082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_738296ca41c8463e : q11EdgeS005G028082P03AtanP4 = N3.frac (54280505537376516575296532272304221947934374364285172571273676114758765643173747966096001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanP4_exact : (q11EdgeS005G028082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G028082P03AtanP4 = N3.frac (54280505537376516575296532272304221947934374364285172571273676114758765643173747966096001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_738296ca41c8463e
  have hBridge2 : q11EdgeS005G028082P03AtanP3 = N3.frac (3556173266510906929608409045386342727578732237639924251963690209249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_501b7ba16d2c3614
  have hBridge3 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge10 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3556173266510906929608409045386342727578732237639924251963690209249 : Int) * (15263740394357423257249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (54280505537376516575296532272304221947934374364285172571273676114758765643173747966096001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P03AtanP3 * (q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (54280505537376516575296532272304221947934374364285172571273676114758765643173747966096001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54280505537376516575296532272304221947934374364285172571273676114758765643173747966096001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (54280505537376516575296532272304221947934374364285172571273676114758765643173747966096001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P03AtanP3 * (q11EdgeS005G028082P03AtanDown ^ 2)) = q11EdgeS005G028082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03AtanDown ^ 2) 3 q11EdgeS005G028082P03AtanP3 q11EdgeS005G028082P03AtanP4 q11EdgeS005G028082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1ec16dbf77a233ed : q11EdgeS005G028082P03AtanP5 = N3.frac (828523544996995727931655717841358284936248697284542999283986624215655060638837856328532666405653815495653161249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanP5_exact : (q11EdgeS005G028082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G028082P03AtanP5 = N3.frac (828523544996995727931655717841358284936248697284542999283986624215655060638837856328532666405653815495653161249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ec16dbf77a233ed
  have hBridge2 : q11EdgeS005G028082P03AtanP4 = N3.frac (54280505537376516575296532272304221947934374364285172571273676114758765643173747966096001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_738296ca41c8463e
  have hBridge3 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge10 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54280505537376516575296532272304221947934374364285172571273676114758765643173747966096001 : Int) * (15263740394357423257249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (828523544996995727931655717841358284936248697284542999283986624215655060638837856328532666405653815495653161249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P03AtanP4 * (q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (828523544996995727931655717841358284936248697284542999283986624215655060638837856328532666405653815495653161249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (828523544996995727931655717841358284936248697284542999283986624215655060638837856328532666405653815495653161249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (828523544996995727931655717841358284936248697284542999283986624215655060638837856328532666405653815495653161249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P03AtanP4 * (q11EdgeS005G028082P03AtanDown ^ 2)) = q11EdgeS005G028082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03AtanDown ^ 2) 4 q11EdgeS005G028082P03AtanP4 q11EdgeS005G028082P03AtanP5 q11EdgeS005G028082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_482ae69a0db41c1d : q11EdgeS005G028082P03AtanP6 = N3.frac (12646368301446853885236162082712877133936494516820303349695474053580675090236856004449956632367417767444632192654098014400381405144001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanP6_exact : (q11EdgeS005G028082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G028082P03AtanP6 = N3.frac (12646368301446853885236162082712877133936494516820303349695474053580675090236856004449956632367417767444632192654098014400381405144001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_482ae69a0db41c1d
  have hBridge2 : q11EdgeS005G028082P03AtanP5 = N3.frac (828523544996995727931655717841358284936248697284542999283986624215655060638837856328532666405653815495653161249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ec16dbf77a233ed
  have hBridge3 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123546511057 : Int) * (123546511057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15263740394357423257249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P03AtanDown ^ 2) = (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanDown) := pow_two q11EdgeS005G028082P03AtanDown
  have hBridge10 : (q11EdgeS005G028082P03AtanDown ^ 2) = N3.frac (15263740394357423257249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (828523544996995727931655717841358284936248697284542999283986624215655060638837856328532666405653815495653161249 : Int) * (15263740394357423257249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12646368301446853885236162082712877133936494516820303349695474053580675090236856004449956632367417767444632192654098014400381405144001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P03AtanP5 * (q11EdgeS005G028082P03AtanDown ^ 2)) = N3.frac (12646368301446853885236162082712877133936494516820303349695474053580675090236856004449956632367417767444632192654098014400381405144001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12646368301446853885236162082712877133936494516820303349695474053580675090236856004449956632367417767444632192654098014400381405144001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12646368301446853885236162082712877133936494516820303349695474053580675090236856004449956632367417767444632192654098014400381405144001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P03AtanP5 * (q11EdgeS005G028082P03AtanDown ^ 2)) = q11EdgeS005G028082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P03AtanDown ^ 2) 5 q11EdgeS005G028082P03AtanP5 q11EdgeS005G028082P03AtanP6 q11EdgeS005G028082P03AtanP5_exact hBridge19
def q11EdgeS005G028082P03AtanSeries : QI := ⟨((17300439536844893736044526488889910834232676587945113630247707597412185997652111235139608044661388030179055488890979795100453794802790302298591231600370626482023 : Rat) / (45045 * 2 ^ 520)), ((17300439536996340433234126553387922118299820109407611514981075268100944177836048986209103269387208883910958269758488705198185067215487232135879561189422840524953 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G028082P03AtanShifted : QI := ⟨((11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G028082P03AtanPositive : QI := ⟨((11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G028082P03AtanValue : QI := ⟨((-830567405725 : Rat) / 1099511627776), ((-830567405723 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_99cd45375561f179 : q11EdgeS005G028082P03AtanSeries.lo = N3.frac (17300439536844893736044526488889910834232676587945113630247707597412185997652111235139608044661388030179055488890979795100453794802790302298591231600370626482023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_122dd3557b2dc3d0 : q11EdgeS005G028082P03AtanSeries.hi = N3.frac (17300439536996340433234126553387922118299820109407611514981075268100944177836048986209103269387208883910958269758488705198185067215487232135879561189422840524953) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanSeries_exact : atser q11EdgeS005G028082P03AtanRatio = q11EdgeS005G028082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082P03AtanRatio q11EdgeS005G028082P03AtanDown q11EdgeS005G028082P03AtanUp q11EdgeS005G028082P03AtanH0 q11EdgeS005G028082P03AtanP6 q11EdgeS005G028082P03AtanSeries
    q11EdgeS005G028082P03AtanDown_exact q11EdgeS005G028082P03AtanUp_exact q11EdgeS005G028082P03AtanH0_exact q11EdgeS005G028082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P03AtanDown = N3.frac (123546511057) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P03AtanUp = N3.frac (61773255529) (549755813888) := by simp only [q11EdgeS005G028082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P03AtanH0 = N3.frac (8910121908492643234189288284029291884846256999051460245254244092757183194719104885938606860233774392185407781852185759839333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6995e1681d7746ec
  have hBridge7 : q11EdgeS005G028082P03AtanP6 = N3.frac (12646368301446853885236162082712877133936494516820303349695474053580675090236856004449956632367417767444632192654098014400381405144001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_482ae69a0db41c1d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (123546511057 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G028082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (123546511057 : Int) * (8910121908492643234189288284029291884846256999051460245254244092757183194719104885938606860233774392185407781852185759839333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1100814474886804289535923145413785466363038461078374871702299399582002267182538475799756816281048061548977936914654911917608101028004981 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanH0) = N3.frac (1100814474886804289535923145413785466363038461078374871702299399582002267182538475799756816281048061548977936914654911917608101028004981) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (123546511057 : Int) * (12646368301446853885236162082712877133936494516820303349695474053580675090236856004449956632367417767444632192654098014400381405144001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1562414681185598042630192907808130623384167589758159480275246022743561485477472203102693408283951663292136505825037674512478466495640516223719057 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanP6) = N3.frac (1562414681185598042630192907808130623384167589758159480275246022743561485477472203102693408283951663292136505825037674512478466495640516223719057) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1562414681185598042630192907808130623384167589758159480275246022743561485477472203102693408283951663292136505825037674512478466495640516223719057 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1562414681185598042630192907808130623384167589758159480275246022743561485477472203102693408283951663292136505825037674512478466495640516223719057 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanP6) / (13 : Rat)) = N3.frac (1562414681185598042630192907808130623384167589758159480275246022743561485477472203102693408283951663292136505825037674512478466495640516223719057) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1100814474886804289535923145413785466363038461078374871702299399582002267182538475799756816281048061548977936914654911917608101028004981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1562414681185598042630192907808130623384167589758159480275246022743561485477472203102693408283951663292136505825037674512478466495640516223719057 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17300439536844893736044526488889910834232676587945113630247707597412185997652111235139608044661388030179055488890979795100453794802790302298591231600370626482023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanH0) - ((q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanP6) / (13 : Rat))) = N3.frac (17300439536844893736044526488889910834232676587945113630247707597412185997652111235139608044661388030179055488890979795100453794802790302298591231600370626482023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1100814474886804289535923145413785466363038461078374871702299399582002267182538475799756816281048061548977936914654911917608101028004981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1562414681185598042630192907808130623384167589758159480275246022743561485477472203102693408283951663292136505825037674512478466495640516223719057 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17300439536855721269785142683325338071083786933165165911644731642610493452589724116233966927028889695498463273917594301085821305887161778071406020377800999547033 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanH0) + ((q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanP6) / (13 : Rat))) = N3.frac (17300439536855721269785142683325338071083786933165165911644731642610493452589724116233966927028889695498463273917594301085821305887161778071406020377800999547033) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((61773255529 : Int) * 1099511627776 - (123546511057 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082P03AtanUp - q11EdgeS005G028082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17300439536855721269785142683325338071083786933165165911644731642610493452589724116233966927028889695498463273917594301085821305887161778071406020377800999547033 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17300439536996340433234126553387922118299820109407611514981075268100944177836048986209103269387208883910958269758488705198185067215487232135879561189422840524953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanH0) + ((q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P03AtanUp - q11EdgeS005G028082P03AtanDown)) = N3.frac (17300439536996340433234126553387922118299820109407611514981075268100944177836048986209103269387208883910958269758488705198185067215487232135879561189422840524953) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G028082P03AtanSeries.lo = N3.frac (17300439536844893736044526488889910834232676587945113630247707597412185997652111235139608044661388030179055488890979795100453794802790302298591231600370626482023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99cd45375561f179
  have hBridge52 : q11EdgeS005G028082P03AtanSeries.hi = N3.frac (17300439536996340433234126553387922118299820109407611514981075268100944177836048986209103269387208883910958269758488705198185067215487232135879561189422840524953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_122dd3557b2dc3d0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17300439536844893736044526488889910834232676587945113630247707597412185997652111235139608044661388030179055488890979795100453794802790302298591231600370626482023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17300439536844893736044526488889910834232676587945113630247707597412185997652111235139608044661388030179055488890979795100453794802790302298591231600370626482023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanH0) - ((q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanP6) / (13 : Rat))) = q11EdgeS005G028082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17300439536996340433234126553387922118299820109407611514981075268100944177836048986209103269387208883910958269758488705198185067215487232135879561189422840524953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17300439536996340433234126553387922118299820109407611514981075268100944177836048986209103269387208883910958269758488705198185067215487232135879561189422840524953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanH0) + ((q11EdgeS005G028082P03AtanDown * q11EdgeS005G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P03AtanUp - q11EdgeS005G028082P03AtanDown)) = q11EdgeS005G028082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0a3a7e00b4601d16 : q11EdgeS005G028082P03AtanShifted.lo = N3.frac (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d95db5548002c2e2 : q11EdgeS005G028082P03AtanShifted.hi = N3.frac (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanShifted_exact : atanS q11EdgeS005G028082P03AtanReduced = q11EdgeS005G028082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082P03AtanReduced q11EdgeS005G028082P03AtanRatio q11EdgeS005G028082P03AtanIndex q11EdgeS005G028082P03AtanSeries q11EdgeS005G028082P03AtanShifted
    q11EdgeS005G028082P03AtanIndex_exact q11EdgeS005G028082P03AtanRatio_exact q11EdgeS005G028082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P03AtanSeries.lo = N3.frac (17300439536844893736044526488889910834232676587945113630247707597412185997652111235139608044661388030179055488890979795100453794802790302298591231600370626482023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99cd45375561f179
  have hBridge9 : q11EdgeS005G028082P03AtanSeries.hi = N3.frac (17300439536996340433234126553387922118299820109407611514981075268100944177836048986209103269387208883910958269758488705198185067215487232135879561189422840524953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_122dd3557b2dc3d0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17300439536844893736044526488889910834232676587945113630247707597412185997652111235139608044661388030179055488890979795100453794802790302298591231600370626482023 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G028082P03AtanSeries.lo) = N3.frac (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17300439536996340433234126553387922118299820109407611514981075268100944177836048986209103269387208883910958269758488705198185067215487232135879561189422840524953 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G028082P03AtanSeries.hi) = N3.frac (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082P03AtanShifted.lo = N3.frac (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a3a7e00b4601d16
  have hBridge21 : q11EdgeS005G028082P03AtanShifted.hi = N3.frac (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d95db5548002c2e2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G028082P03AtanSeries.lo) = q11EdgeS005G028082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G028082P03AtanSeries.hi) = q11EdgeS005G028082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2702c05fd0357d59 : q11EdgeS005G028082P03AtanPositive.lo = N3.frac (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88ece6d6507fc22c : q11EdgeS005G028082P03AtanPositive.hi = N3.frac (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P03AtanPositive_exact : atanP q11EdgeS005G028082P03AtanMagnitude = q11EdgeS005G028082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082P03AtanMagnitude q11EdgeS005G028082P03AtanReduced q11EdgeS005G028082P03AtanShifted q11EdgeS005G028082P03AtanPositive
    q11EdgeS005G028082P03AtanReduced_exact q11EdgeS005G028082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P03AtanMagnitude = N3.frac (2323918663412579982009) (2467718142181250000000) := by simp only [q11EdgeS005G028082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2467718142181250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2323918663412579982009 : Int) * 1 ≤ (1 : Int) * 2467718142181250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P03AtanShifted.lo = N3.frac (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a3a7e00b4601d16
  have hBridge10 : q11EdgeS005G028082P03AtanShifted.hi = N3.frac (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d95db5548002c2e2
  have hBridge11 : q11EdgeS005G028082P03AtanPositive.lo = N3.frac (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2702c05fd0357d59
  have hBridge12 : q11EdgeS005G028082P03AtanPositive.hi = N3.frac (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88ece6d6507fc22c
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G028082P03AtanShifted.lo = q11EdgeS005G028082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G028082P03AtanShifted.hi = q11EdgeS005G028082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G028082P03AtanValue_exact : atanI q11EdgeS005G028082P03AtanArgument = q11EdgeS005G028082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082P03AtanArgument q11EdgeS005G028082P03AtanMagnitude q11EdgeS005G028082P03AtanPositive q11EdgeS005G028082P03AtanValue
    q11EdgeS005G028082P03AtanMagnitude_exact q11EdgeS005G028082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P03AtanArgument = N3.frac (-2323918663412579982009) (2467718142181250000000) := by simp only [q11EdgeS005G028082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2467718142181250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2323918663412579982009 : Int) * 1 < (0 : Int) * 2467718142181250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P03AtanPositive.lo = N3.frac (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2702c05fd0357d59
  have hBridge10 : q11EdgeS005G028082P03AtanPositive.hi = N3.frac (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88ece6d6507fc22c
  have hBridge11 : (-q11EdgeS005G028082P03AtanPositive.hi) = N3.frac (-11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-830567405725 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11699442876598389899858380078105918057566599245973572850701589204096231844289013262118135658072714111009126148904455865145483679466992596045315059134768486542454905480281063424 rfl
  have hInt14 : (-11138314607708997894608896835361568009097387012828922804549434250919661629109160169272437888822114118231763659103776786651252370344836545369764460491711706898719540471081513801 : Int) * 1099511627776 < ((-830567405725 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3045545116669781153616032911254002323593264850427412493525896763492802841615843270353554472809321164877042919748138474715535452643948156963403293391575705457545094519718936575 rfl
  have hBridge15 : (rdn (-q11EdgeS005G028082P03AtanPositive.hi)) = N3.frac (-830567405725) 1099511627776 := root129_rdn_cert (-830567405725 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G028082P03AtanPositive.lo) = N3.frac (-11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-830567405723 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12834792094770712319506497594040962758809957574413001908000419770004351066392877111564451968950742886659840464541183188985030035128489899311177404195672147848220609948644540415 rfl
  have hInt19 : (-11138314607694554812052724228912602655954379411833877279621406284683906111505569723341098470308444669172674653597804256256487715366464776660350034683398734624587889684473138359 : Int) * 1099511627776 ≤ (-830567405723 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1910195898497458733967915395318957622349906521987983436227066197584683619511979420907238161931292389226328604111411150875989096982450853697540948330672044151779390051355459584 rfl
  have hBridge20 : (rup (-q11EdgeS005G028082P03AtanPositive.lo)) = N3.frac (-830567405723) 1099511627776 := root129_rup_cert (-830567405723 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P03AtanValue.lo = N3.frac (-830567405725) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G028082P03AtanValue.hi = N3.frac (-830567405723) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-830567405725 : Int) * 1099511627776 = (-830567405725 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G028082P03AtanPositive.hi)) = q11EdgeS005G028082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-830567405723 : Int) * 1099511627776 = (-830567405723 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G028082P03AtanPositive.lo)) = q11EdgeS005G028082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G028082P03 : EV := ⟨⟨((234998101693 : Rat) / 1099511627776), ((117499050917 : Rat) / 549755813888)⟩, ⟨((-379625410907 : Rat) / 2199023255552), ((-379625410423 : Rat) / 2199023255552)⟩, ⟨((-830567405725 : Rat) / 1099511627776), ((-830567405723 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G028082P03AtU_exact : edge q11EdgeS005G028082P03U q11EdgeS005G028082Y = q11EdgeS005G028082P03 := by
  refine q11Edge082_exact q11EdgeS005G028082P03U q11EdgeS005G028082Y q11EdgeS005G028082P03LogArgument q11EdgeS005G028082P03AtanArgument q11EdgeS005G028082P03LogValue q11EdgeS005G028082P03AtanValue q11EdgeS005G028082P03
    q11EdgeS005G028082P03LogArgument_exact q11EdgeS005G028082P03AtanArgument_exact q11EdgeS005G028082P03LogValue_exact q11EdgeS005G028082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P03U = N3.frac (-2323918663412579982009) (4028452223184442701250) := by simp only [q11EdgeS005G028082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (4028452223184442701250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-2323918663412579982009 : Int) * 1 < (0 : Int) * 4028452223184442701250 := by decide +kernel
  have hBridge19 : q11EdgeS005G028082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082P03LogValue.lo = N3.frac (-379625410907) (1099511627776) := by simp only [q11EdgeS005G028082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082P03LogValue.hi = N3.frac (-379625410423) (1099511627776) := by simp only [q11EdgeS005G028082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-379625410907 : Int) * (2199023255552 : Int) = (-379625410907 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.lo) = N3.frac (-379625410907) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-379625410423 : Int) * (2199023255552 : Int) = (-379625410423 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.hi) = N3.frac (-379625410423) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082P03AtanValue.lo = N3.frac (-830567405725) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082P03AtanValue.hi = N3.frac (-830567405723) (1099511627776) := by simp only [q11EdgeS005G028082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-379625410423 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2578648665975 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.hi) - (1 : Rat)) = N3.frac (-2578648665975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4028452223184442701250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2323918663412579982009 : Int) * (-2578648665975 : Int) * (354346404906509811258463197593600 : Int) = (239702790449730176465619894017751 : Int) * 4028452223184442701250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.hi) - (1 : Rat))) = N3.frac (239702790449730176465619894017751) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (-830567405725 : Int) * (55366625766642158009134874624 : Int) = (-25620078192649968815470703125 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082P03AtanValue.lo) = N3.frac (-25620078192649968815470703125) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (354346404906509811258463197593600 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((239702790449730176465619894017751 : Int) * 55366625766642158009134874624 + (-25620078192649968815470703125 : Int) * 354346404906509811258463197593600) * (354346404906509811258463197593600 : Int) = (75734290016770376046607394017751 : Int) * 354346404906509811258463197593600 * 55366625766642158009134874624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P03AtanValue.lo)) = N3.frac (75734290016770376046607394017751) (354346404906509811258463197593600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-379625410907 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2578648666459 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2578648666459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4028452223184442701250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2323918663412579982009 : Int) * (-2578648666459 : Int) * (8858660122662745281461579939840000 : Int) = (5992569762368031044732186061736131 : Int) * 4028452223184442701250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.lo) - (1 : Rat))) = N3.frac (5992569762368031044732186061736131) (8858660122662745281461579939840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (-830567405723 : Int) * (55366625766642158009134874624 : Int) = (-25620078192588275861916171875 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082P03AtanValue.hi) = N3.frac (-25620078192588275861916171875) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5992569762368031044732186061736131 : Int) * 55366625766642158009134874624 + (-25620078192588275861916171875 : Int) * 8858660122662745281461579939840000) * (8858660122662745281461579939840000 : Int) = (1893357251553906906825598561736131 : Int) * 8858660122662745281461579939840000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P03AtanValue.hi)) = N3.frac (1893357251553906906825598561736131) (8858660122662745281461579939840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (354346404906509811258463197593600 : Nat) := by decide +kernel
  have hInt79 : (234998101693 : Int) * 354346404906509811258463197593600 ≤ (75734290016770376046607394017751 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (75734290016770376046607394017751 : Int) * 1099511627776 < ((234998101693 : Int)+1) * 354346404906509811258463197593600 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P03AtanValue.lo))) = N3.frac (234998101693) 1099511627776 := root129_rdn_cert (234998101693 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8858660122662745281461579939840000 : Nat) := by decide +kernel
  have hInt83 : ((234998101834 : Int)-1) * 8858660122662745281461579939840000 < (1893357251553906906825598561736131 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1893357251553906906825598561736131 : Int) * 1099511627776 ≤ (234998101834 : Int) * 8858660122662745281461579939840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P03AtanValue.hi))) = N3.frac (234998101834) 1099511627776 := root129_rup_cert (234998101834 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082P03.g.lo = N3.frac (234998101693) (1099511627776) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (234998101693 : Int) * 1099511627776 = (234998101693 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P03AtanValue.lo))) = q11EdgeS005G028082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082P03.g.hi = N3.frac (117499050917) (549755813888) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (234998101834 : Int) * 549755813888 = (117499050917 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P03AtanValue.hi))) = q11EdgeS005G028082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082P03.l.lo = N3.frac (-379625410907) (2199023255552) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-379625410907 : Int) * 2199023255552 = (-379625410907 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.lo) = q11EdgeS005G028082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082P03.l.hi = N3.frac (-379625410423) (2199023255552) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-379625410423 : Int) * 2199023255552 = (-379625410423 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P03LogValue.hi) = q11EdgeS005G028082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082P03.a.lo = N3.frac (-830567405725) (1099511627776) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-830567405725 : Int) * 1099511627776 = (-830567405725 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082P03AtanValue.lo = q11EdgeS005G028082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082P03.a.hi = N3.frac (-830567405723) (1099511627776) := by simp only [q11EdgeS005G028082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-830567405723 : Int) * 1099511627776 = (-830567405723 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082P03AtanValue.hi = q11EdgeS005G028082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082P03_exact : edge (q11EdgeS005G028082X - pinnedEdge 3) q11EdgeS005G028082Y = q11EdgeS005G028082P03 := by
  rw [q11EdgeS005G028082P03U_exact]
  exact q11EdgeS005G028082P03AtU_exact

end Li2Lean.P0.Q11Data
end
