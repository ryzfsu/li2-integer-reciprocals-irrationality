/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G020.Coordinates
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

def q11EdgeS005G020082P01U : Rat := ((200904265557246527863 : Rat) / 11787120591094351622500)
def q11EdgeS005G020082P01LogArgument : Rat := ((121796835253313819992399384764205369235346769 : Rat) / 138936211829000457185736920023668382506250000)
def q11EdgeS005G020082P01AtanArgument : Rat := ((200904265557246527863 : Rat) / 11034331548825000000000)
theorem q11EdgeS005G020082P01U_exact : q11EdgeS005G020082X - pinnedEdge 1 = q11EdgeS005G020082P01U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 32 - (12 : Int) * 23574241182188703245000) * (11787120591094351622500 : Int) = (200904265557246527863 : Int) * 23574241182188703245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X - pinnedEdge 1) = N3.frac (200904265557246527863) (11787120591094351622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082P01U = N3.frac (200904265557246527863) (11787120591094351622500) := by simp only [q11EdgeS005G020082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (200904265557246527863 : Int) * 11787120591094351622500 = (200904265557246527863 : Int) * 11787120591094351622500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X - pinnedEdge 1) = q11EdgeS005G020082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082P01LogArgument_exact : q11EdgeS005G020082P01U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082P01LogArgument := by
  have hBridge1 : q11EdgeS005G020082P01U = N3.frac (200904265557246527863) (11787120591094351622500) := by simp only [q11EdgeS005G020082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200904265557246527863 : Int) * (200904265557246527863 : Int) * (138936211829000457185736920023668382506250000 : Int) = (40362523919096633518759764205369235346769 : Int) * 11787120591094351622500 * 11787120591094351622500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P01U * q11EdgeS005G020082P01U) = N3.frac (40362523919096633518759764205369235346769) (138936211829000457185736920023668382506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01U ^ 2) = (q11EdgeS005G020082P01U * q11EdgeS005G020082P01U) := pow_two q11EdgeS005G020082P01U
  have hBridge8 : (q11EdgeS005G020082P01U ^ 2) = N3.frac (40362523919096633518759764205369235346769) (138936211829000457185736920023668382506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4413732619530000000 : Int) * (4413732619530000000 : Int) * (22229793892640073149717907203786941201 : Int) = (19481035636703155737420900000000000000 : Int) * 4714848236437740649 * 4714848236437740649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G020082Y * q11EdgeS005G020082Y) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G020082Y ^ 2) = (q11EdgeS005G020082Y * q11EdgeS005G020082Y) := pow_two q11EdgeS005G020082Y
  have hBridge16 : (q11EdgeS005G020082Y ^ 2) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := hBridge15.trans hBridge14
  have hInt17 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((40362523919096633518759764205369235346769 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 138936211829000457185736920023668382506250000) * (138936211829000457185736920023668382506250000 : Int) = (121796835253313819992399384764205369235346769 : Int) * 138936211829000457185736920023668382506250000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082P01U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (121796835253313819992399384764205369235346769) (138936211829000457185736920023668382506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082P01LogArgument = N3.frac (121796835253313819992399384764205369235346769) (138936211829000457185736920023668382506250000) := by simp only [q11EdgeS005G020082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (121796835253313819992399384764205369235346769 : Int) * 138936211829000457185736920023668382506250000 = (121796835253313819992399384764205369235346769 : Int) * 138936211829000457185736920023668382506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082P01U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082P01AtanArgument_exact : q11EdgeS005G020082P01U / q11EdgeS005G020082Y = q11EdgeS005G020082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G020082P01U = N3.frac (200904265557246527863) (11787120591094351622500) := by simp only [q11EdgeS005G020082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (200904265557246527863 : Int) * 4714848236437740649 * (11034331548825000000000 : Int) = (200904265557246527863 : Int) * 11787120591094351622500 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P01U / q11EdgeS005G020082Y) = N3.frac (200904265557246527863) (11034331548825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082P01AtanArgument = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (200904265557246527863 : Int) * 11034331548825000000000 = (200904265557246527863 : Int) * 11034331548825000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P01U / q11EdgeS005G020082Y) = q11EdgeS005G020082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082P01LogK : Int := 0
def q11EdgeS005G020082P01LogDown : Rat := ((963874247213 : Rat) / 1099511627776)
def q11EdgeS005G020082P01LogUp : Rat := ((481937123607 : Rat) / 549755813888)
def q11EdgeS005G020082P01LogY : Rat := ((-135637380563 : Rat) / 2063385874989)
theorem q11EdgeS005G020082P01LogK_exact : logRed q11EdgeS005G020082P01LogArgument = q11EdgeS005G020082P01LogK := by
  have hBridge1 : q11EdgeS005G020082P01LogArgument = N3.frac (121796835253313819992399384764205369235346769) (138936211829000457185736920023668382506250000) := by simp only [q11EdgeS005G020082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (138936211829000457185736920023668382506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-12777109833420670599899999406466346206122671 : Int) * 121796835253313819992399384764205369235346769 + (11200906667226419863905315437657426902010022 : Int) * 138936211829000457185736920023668382506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082P01LogArgument.num = (121796835253313819992399384764205369235346769 : Int) ∧ q11EdgeS005G020082P01LogArgument.den = (138936211829000457185736920023668382506250000 : Nat) := N3.canonical hInt2 (-12777109833420670599899999406466346206122671) (11200906667226419863905315437657426902010022) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 121796835253313819992399384764205369235346769 := by decide +kernel
  have hInt6 : (121796835253313819992399384764205369235346769 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 121796835253313819992399384764205369235346769 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 138936211829000457185736920023668382506250000 := by decide +kernel
  have hInt9 : (138936211829000457185736920023668382506250000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 138936211829000457185736920023668382506250000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (121796835253313819992399384764205369235346769 : Int) * 1 * (138936211829000457185736920023668382506250000 : Int) = (121796835253313819992399384764205369235346769 : Int) * 138936211829000457185736920023668382506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P01LogArgument / pow2z (0 : Int)) = N3.frac (121796835253313819992399384764205369235346769) (138936211829000457185736920023668382506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (138936211829000457185736920023668382506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (121796835253313819992399384764205369235346769 : Int) * 3 ≤ (4 : Int) * 138936211829000457185736920023668382506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082P01LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (138936211829000457185736920023668382506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 138936211829000457185736920023668382506250000 ≤ (121796835253313819992399384764205369235346769 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082P01LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082P01LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 121796835253313819992399384764205369235346769 : Int) - (Nat.log2 138936211829000457185736920023668382506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082P01LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G020082P01LogDown_exact : rdn (q11EdgeS005G020082P01LogArgument / pow2z q11EdgeS005G020082P01LogK) = q11EdgeS005G020082P01LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P01LogArgument = N3.frac (121796835253313819992399384764205369235346769) (138936211829000457185736920023668382506250000) := by simp only [q11EdgeS005G020082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (121796835253313819992399384764205369235346769 : Int) * 1 * (138936211829000457185736920023668382506250000 : Int) = (121796835253313819992399384764205369235346769 : Int) * 138936211829000457185736920023668382506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P01LogArgument / pow2z q11EdgeS005G020082P01LogK) = N3.frac (121796835253313819992399384764205369235346769) (138936211829000457185736920023668382506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138936211829000457185736920023668382506250000 : Nat) := by decide +kernel
  have hInt17 : (963874247213 : Int) * 138936211829000457185736920023668382506250000 ≤ (121796835253313819992399384764205369235346769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (121796835253313819992399384764205369235346769 : Int) * 1099511627776 < ((963874247213 : Int)+1) * 138936211829000457185736920023668382506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082P01LogArgument / pow2z q11EdgeS005G020082P01LogK)) = N3.frac (963874247213) 1099511627776 := root129_rdn_cert (963874247213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P01LogDown = N3.frac (963874247213) (1099511627776) := by simp only [q11EdgeS005G020082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (963874247213 : Int) * 1099511627776 = (963874247213 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082P01LogArgument / pow2z q11EdgeS005G020082P01LogK)) = q11EdgeS005G020082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P01LogUp_exact : rup (q11EdgeS005G020082P01LogArgument / pow2z q11EdgeS005G020082P01LogK) = q11EdgeS005G020082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P01LogArgument = N3.frac (121796835253313819992399384764205369235346769) (138936211829000457185736920023668382506250000) := by simp only [q11EdgeS005G020082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (121796835253313819992399384764205369235346769 : Int) * 1 * (138936211829000457185736920023668382506250000 : Int) = (121796835253313819992399384764205369235346769 : Int) * 138936211829000457185736920023668382506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P01LogArgument / pow2z q11EdgeS005G020082P01LogK) = N3.frac (121796835253313819992399384764205369235346769) (138936211829000457185736920023668382506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138936211829000457185736920023668382506250000 : Nat) := by decide +kernel
  have hInt17 : ((963874247214 : Int)-1) * 138936211829000457185736920023668382506250000 < (121796835253313819992399384764205369235346769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (121796835253313819992399384764205369235346769 : Int) * 1099511627776 ≤ (963874247214 : Int) * 138936211829000457185736920023668382506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082P01LogArgument / pow2z q11EdgeS005G020082P01LogK)) = N3.frac (963874247214) 1099511627776 := root129_rup_cert (963874247214 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P01LogUp = N3.frac (481937123607) (549755813888) := by simp only [q11EdgeS005G020082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (963874247214 : Int) * 549755813888 = (481937123607 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082P01LogArgument / pow2z q11EdgeS005G020082P01LogK)) = q11EdgeS005G020082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P01LogY_exact : logCoordinate q11EdgeS005G020082P01LogDown = q11EdgeS005G020082P01LogY := by
  have hBridge1 : q11EdgeS005G020082P01LogDown = N3.frac (963874247213) (1099511627776) := by simp only [q11EdgeS005G020082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((963874247213 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135637380563 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082P01LogDown - (1 : Rat)) = N3.frac (-135637380563) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((963874247213 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2063385874989 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P01LogDown + (1 : Rat)) = N3.frac (2063385874989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-135637380563 : Int) * 1099511627776 * (2063385874989 : Int) = (-135637380563 : Int) * 1099511627776 * (2063385874989 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082P01LogDown - (1 : Rat)) / (q11EdgeS005G020082P01LogDown + (1 : Rat))) = N3.frac (-135637380563) (2063385874989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082P01LogDown = ((q11EdgeS005G020082P01LogDown - (1 : Rat)) / (q11EdgeS005G020082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082P01LogDown = N3.frac (-135637380563) (2063385874989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-135637380563 : Int) * 2063385874989 = (-135637380563 : Int) * 2063385874989 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082P01LogDown = q11EdgeS005G020082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082P01LogH0 : Rat := ((539376455125927549959883907328058375281119571581926630996016227092135058619006148689760098916773397234587361989914756667220332 : Rat) / 538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385)
def q11EdgeS005G020082P01LogH1 : Rat := ((42277676251393674867655041373889401095539565940981282371870561073644692746783643885064431459615197163 : Rat) / 126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185)
def q11EdgeS005G020082P01LogH2 : Rat := ((5960961929677454651895957488658819618611968418274998885847639724023335711072 : Rat) / 29712791052158385758942786810926116719233476830421145740512001118223873300985)
def q11EdgeS005G020082P01LogH3 : Rat := ((200067620493235346499629953309426153057169281937575 : Rat) / 1395765752933513083485351763716248470654056066627357)
def q11EdgeS005G020082P01LogH4 : Rat := ((5222083494577695700558228 : Rat) / 46833173960145332493251331)
def q11EdgeS005G020082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P01LogP1 : Rat := ((18397499005992090196969 : Rat) / 4257561269104121135750121)
def q11EdgeS005G020082P01LogP2 : Rat := ((338467969675479946849199105990611989216786961 : Rat) / 18126827960175494590718854074236993125377351514641)
def q11EdgeS005G020082P01LogP3 : Rat := ((6226964135664803249758637856988405202959033800541408885179800921209 : Rat) / 77176080654956846127124121586821082387619420338756222702628574333049021561)
def q11EdgeS005G020082P01LogP4 : Rat := ((114560566496241612876825899957913195351224414372174750691210601693779456297947444459615521 : Rat) / 328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881)
def q11EdgeS005G020082P01LogP5 : Rat := ((2107627908240495824121136245951122007175288579729993079917482629792890456662371758808745718004406754994899555849 : Rat) / 1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601)
def q11EdgeS005G020082P01LogP6 : Rat := ((38775082346855710211598934044729762445202708367015493534812517259211827832977844854450012088811355360808770585979803455197605026021681 : Rat) / 5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721)
theorem q11EdgeS005G020082P01LogH6_exact : hsum (q11EdgeS005G020082P01LogY ^ 2) 6 0 = q11EdgeS005G020082P01LogH6 := by
  have hBridge1 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge8 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082P01LogH5_exact : hsum (q11EdgeS005G020082P01LogY ^ 2) 5 1 = q11EdgeS005G020082P01LogH5 := by
  have hBridge1 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge8 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18397499005992090196969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4257561269104121135750121 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH6)) = q11EdgeS005G020082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 5 0 q11EdgeS005G020082P01LogH6 q11EdgeS005G020082P01LogH5 q11EdgeS005G020082P01LogH6_exact hBridge32
theorem q11EdgeS005G020082P01LogH4_exact : hsum (q11EdgeS005G020082P01LogY ^ 2) 4 2 = q11EdgeS005G020082P01LogH4 := by
  have hBridge1 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge8 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P01LogH4 = N3.frac (5222083494577695700558228) (46833173960145332493251331) := by simp only [q11EdgeS005G020082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46833173960145332493251331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18397499005992090196969 : Int) * (1 : Int) * (46833173960145332493251331 : Int) = (18397499005992090196969 : Int) * 4257561269104121135750121 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH5) = N3.frac (18397499005992090196969) (46833173960145332493251331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46833173960145332493251331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46833173960145332493251331 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46833173960145332493251331 + (18397499005992090196969 : Int) * 9) * (46833173960145332493251331 : Int) = (5222083494577695700558228 : Int) * 9 * 46833173960145332493251331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH5)) = N3.frac (5222083494577695700558228) (46833173960145332493251331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46833173960145332493251331 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46833173960145332493251331 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5222083494577695700558228 : Int) * 46833173960145332493251331 = (5222083494577695700558228 : Int) * 46833173960145332493251331 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH5)) = q11EdgeS005G020082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 4 1 q11EdgeS005G020082P01LogH5 q11EdgeS005G020082P01LogH4 q11EdgeS005G020082P01LogH5_exact hBridge32
theorem q11EdgeS005G020082P01LogH3_exact : hsum (q11EdgeS005G020082P01LogY ^ 2) 3 3 = q11EdgeS005G020082P01LogH3 := by
  have hBridge1 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge8 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P01LogH3 = N3.frac (200067620493235346499629953309426153057169281937575) (1395765752933513083485351763716248470654056066627357) := by simp only [q11EdgeS005G020082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P01LogH4 = N3.frac (5222083494577695700558228) (46833173960145332493251331) := by simp only [q11EdgeS005G020082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46833173960145332493251331 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (199395107561930440497907394816606924379150866661051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18397499005992090196969 : Int) * (5222083494577695700558228 : Int) * (199395107561930440497907394816606924379150866661051 : Int) = (96073275900700857388936927545604096859773610932 : Int) * 4257561269104121135750121 * 46833173960145332493251331 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH4) = N3.frac (96073275900700857388936927545604096859773610932) (199395107561930440497907394816606924379150866661051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (199395107561930440497907394816606924379150866661051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1395765752933513083485351763716248470654056066627357 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 199395107561930440497907394816606924379150866661051 + (96073275900700857388936927545604096859773610932 : Int) * 7) * (1395765752933513083485351763716248470654056066627357 : Int) = (200067620493235346499629953309426153057169281937575 : Int) * 7 * 199395107561930440497907394816606924379150866661051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH4)) = N3.frac (200067620493235346499629953309426153057169281937575) (1395765752933513083485351763716248470654056066627357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1395765752933513083485351763716248470654056066627357 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1395765752933513083485351763716248470654056066627357 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (200067620493235346499629953309426153057169281937575 : Int) * 1395765752933513083485351763716248470654056066627357 = (200067620493235346499629953309426153057169281937575 : Int) * 1395765752933513083485351763716248470654056066627357 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH4)) = q11EdgeS005G020082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 3 2 q11EdgeS005G020082P01LogH4 q11EdgeS005G020082P01LogH3 q11EdgeS005G020082P01LogH4_exact hBridge32
theorem q11EdgeS005G020082P01LogH2_exact : hsum (q11EdgeS005G020082P01LogY ^ 2) 2 4 = q11EdgeS005G020082P01LogH2 := by
  have hBridge1 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge8 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P01LogH2 = N3.frac (5960961929677454651895957488658819618611968418274998885847639724023335711072) (29712791052158385758942786810926116719233476830421145740512001118223873300985) := by simp only [q11EdgeS005G020082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P01LogH3 = N3.frac (200067620493235346499629953309426153057169281937575) (1395765752933513083485351763716248470654056066627357) := by simp only [q11EdgeS005G020082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1395765752933513083485351763716248470654056066627357 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5942558210431677151788557362185223343846695366084229148102400223644774660197 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18397499005992090196969 : Int) * (200067620493235346499629953309426153057169281937575 : Int) * (5942558210431677151788557362185223343846695366084229148102400223644774660197 : Int) = (3680743849155500021480025294719254953054610438153947549047900075712210175 : Int) * 4257561269104121135750121 * 1395765752933513083485351763716248470654056066627357 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH3) = N3.frac (3680743849155500021480025294719254953054610438153947549047900075712210175) (5942558210431677151788557362185223343846695366084229148102400223644774660197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5942558210431677151788557362185223343846695366084229148102400223644774660197 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29712791052158385758942786810926116719233476830421145740512001118223873300985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5942558210431677151788557362185223343846695366084229148102400223644774660197 + (3680743849155500021480025294719254953054610438153947549047900075712210175 : Int) * 5) * (29712791052158385758942786810926116719233476830421145740512001118223873300985 : Int) = (5960961929677454651895957488658819618611968418274998885847639724023335711072 : Int) * 5 * 5942558210431677151788557362185223343846695366084229148102400223644774660197 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH3)) = N3.frac (5960961929677454651895957488658819618611968418274998885847639724023335711072) (29712791052158385758942786810926116719233476830421145740512001118223873300985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29712791052158385758942786810926116719233476830421145740512001118223873300985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29712791052158385758942786810926116719233476830421145740512001118223873300985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5960961929677454651895957488658819618611968418274998885847639724023335711072 : Int) * 29712791052158385758942786810926116719233476830421145740512001118223873300985 = (5960961929677454651895957488658819618611968418274998885847639724023335711072 : Int) * 29712791052158385758942786810926116719233476830421145740512001118223873300985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH3)) = q11EdgeS005G020082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 2 3 q11EdgeS005G020082P01LogH3 q11EdgeS005G020082P01LogH2 q11EdgeS005G020082P01LogH3_exact hBridge32
theorem q11EdgeS005G020082P01LogH1_exact : hsum (q11EdgeS005G020082P01LogY ^ 2) 1 5 = q11EdgeS005G020082P01LogH1 := by
  have hBridge1 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge8 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P01LogH1 = N3.frac (42277676251393674867655041373889401095539565940981282371870561073644692746783643885064431459615197163) (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185) := by simp only [q11EdgeS005G020082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P01LogH2 = N3.frac (5960961929677454651895957488658819618611968418274998885847639724023335711072) (29712791052158385758942786810926116719233476830421145740512001118223873300985) := by simp only [q11EdgeS005G020082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29712791052158385758942786810926116719233476830421145740512001118223873300985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18397499005992090196969 : Int) * (5960961929677454651895957488658819618611968418274998885847639724023335711072 : Int) * (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 : Int) = (109666791175997663824126915573360958512106547395373505025225311428186633781558147410109832154140768 : Int) * 4257561269104121135750121 * 29712791052158385758942786810926116719233476830421145740512001118223873300985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH2) = N3.frac (109666791175997663824126915573360958512106547395373505025225311428186633781558147410109832154140768) (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 + (109666791175997663824126915573360958512106547395373505025225311428186633781558147410109832154140768 : Int) * 3) * (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 : Int) = (42277676251393674867655041373889401095539565940981282371870561073644692746783643885064431459615197163 : Int) * 3 * 126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH2)) = N3.frac (42277676251393674867655041373889401095539565940981282371870561073644692746783643885064431459615197163) (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42277676251393674867655041373889401095539565940981282371870561073644692746783643885064431459615197163 : Int) * 126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 = (42277676251393674867655041373889401095539565940981282371870561073644692746783643885064431459615197163 : Int) * 126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH2)) = q11EdgeS005G020082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 1 4 q11EdgeS005G020082P01LogH2 q11EdgeS005G020082P01LogH1 q11EdgeS005G020082P01LogH2_exact hBridge32
theorem q11EdgeS005G020082P01LogH0_exact : hsum (q11EdgeS005G020082P01LogY ^ 2) 0 6 = q11EdgeS005G020082P01LogH0 := by
  have hBridge1 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge8 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P01LogH0 = N3.frac (539376455125927549959883907328058375281119571581926630996016227092135058619006148689760098916773397234587361989914756667220332) (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385) := by simp only [q11EdgeS005G020082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P01LogH1 = N3.frac (42277676251393674867655041373889401095539565940981282371870561073644692746783643885064431459615197163) (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185) := by simp only [q11EdgeS005G020082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18397499005992090196969 : Int) * (42277676251393674867655041373889401095539565940981282371870561073644692746783643885064431459615197163 : Int) * (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 : Int) = (777803506810670531400613894819576724639002854643830323521833571598621238973007512667625283042322411693196963937386439998947 : Int) * 4257561269104121135750121 * 126504028380653031611492743374948120411082378180757726600536007286649518339006257212962964882383169185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH1) = N3.frac (777803506810670531400613894819576724639002854643830323521833571598621238973007512667625283042322411693196963937386439998947) (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 + (777803506810670531400613894819576724639002854643830323521833571598621238973007512667625283042322411693196963937386439998947 : Int) * 1) * (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 : Int) = (539376455125927549959883907328058375281119571581926630996016227092135058619006148689760098916773397234587361989914756667220332 : Int) * 1 * 538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH1)) = N3.frac (539376455125927549959883907328058375281119571581926630996016227092135058619006148689760098916773397234587361989914756667220332) (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (539376455125927549959883907328058375281119571581926630996016227092135058619006148689760098916773397234587361989914756667220332 : Int) * 538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 = (539376455125927549959883907328058375281119571581926630996016227092135058619006148689760098916773397234587361989914756667220332 : Int) * 538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P01LogY ^ 2) * q11EdgeS005G020082P01LogH1)) = q11EdgeS005G020082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 0 5 q11EdgeS005G020082P01LogH1 q11EdgeS005G020082P01LogH0 q11EdgeS005G020082P01LogH1_exact hBridge32
theorem q11EdgeS005G020082P01LogP0_exact : (q11EdgeS005G020082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P01LogP0 := by
  have hBridge1 : q11EdgeS005G020082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082P01LogP1_exact : (q11EdgeS005G020082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P01LogP1 := by
  have hBridge1 : q11EdgeS005G020082P01LogP1 = N3.frac (18397499005992090196969) (4257561269104121135750121) := by simp only [q11EdgeS005G020082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge10 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (18397499005992090196969 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 1 * 4257561269104121135750121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P01LogP0 * (q11EdgeS005G020082P01LogY ^ 2)) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18397499005992090196969 : Int) * 4257561269104121135750121 = (18397499005992090196969 : Int) * 4257561269104121135750121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P01LogP0 * (q11EdgeS005G020082P01LogY ^ 2)) = q11EdgeS005G020082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 0 q11EdgeS005G020082P01LogP0 q11EdgeS005G020082P01LogP1 q11EdgeS005G020082P01LogP0_exact hBridge19
theorem q11EdgeS005G020082P01LogP2_exact : (q11EdgeS005G020082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P01LogP2 := by
  have hBridge1 : q11EdgeS005G020082P01LogP2 = N3.frac (338467969675479946849199105990611989216786961) (18126827960175494590718854074236993125377351514641) := by simp only [q11EdgeS005G020082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P01LogP1 = N3.frac (18397499005992090196969) (4257561269104121135750121) := by simp only [q11EdgeS005G020082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge10 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge9.trans hBridge8
  have hInt11 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18126827960175494590718854074236993125377351514641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18397499005992090196969 : Int) * (18397499005992090196969 : Int) * (18126827960175494590718854074236993125377351514641 : Int) = (338467969675479946849199105990611989216786961 : Int) * 4257561269104121135750121 * 4257561269104121135750121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P01LogP1 * (q11EdgeS005G020082P01LogY ^ 2)) = N3.frac (338467969675479946849199105990611989216786961) (18126827960175494590718854074236993125377351514641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18126827960175494590718854074236993125377351514641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18126827960175494590718854074236993125377351514641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (338467969675479946849199105990611989216786961 : Int) * 18126827960175494590718854074236993125377351514641 = (338467969675479946849199105990611989216786961 : Int) * 18126827960175494590718854074236993125377351514641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P01LogP1 * (q11EdgeS005G020082P01LogY ^ 2)) = q11EdgeS005G020082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 1 q11EdgeS005G020082P01LogP1 q11EdgeS005G020082P01LogP2 q11EdgeS005G020082P01LogP1_exact hBridge19
theorem q11EdgeS005G020082P01LogP3_exact : (q11EdgeS005G020082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P01LogP3 := by
  have hBridge1 : q11EdgeS005G020082P01LogP3 = N3.frac (6226964135664803249758637856988405202959033800541408885179800921209) (77176080654956846127124121586821082387619420338756222702628574333049021561) := by simp only [q11EdgeS005G020082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P01LogP2 = N3.frac (338467969675479946849199105990611989216786961) (18126827960175494590718854074236993125377351514641) := by simp only [q11EdgeS005G020082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge10 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge9.trans hBridge8
  have hInt11 : (18126827960175494590718854074236993125377351514641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (77176080654956846127124121586821082387619420338756222702628574333049021561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (338467969675479946849199105990611989216786961 : Int) * (18397499005992090196969 : Int) * (77176080654956846127124121586821082387619420338756222702628574333049021561 : Int) = (6226964135664803249758637856988405202959033800541408885179800921209 : Int) * 18126827960175494590718854074236993125377351514641 * 4257561269104121135750121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P01LogP2 * (q11EdgeS005G020082P01LogY ^ 2)) = N3.frac (6226964135664803249758637856988405202959033800541408885179800921209) (77176080654956846127124121586821082387619420338756222702628574333049021561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77176080654956846127124121586821082387619420338756222702628574333049021561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (77176080654956846127124121586821082387619420338756222702628574333049021561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6226964135664803249758637856988405202959033800541408885179800921209 : Int) * 77176080654956846127124121586821082387619420338756222702628574333049021561 = (6226964135664803249758637856988405202959033800541408885179800921209 : Int) * 77176080654956846127124121586821082387619420338756222702628574333049021561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P01LogP2 * (q11EdgeS005G020082P01LogY ^ 2)) = q11EdgeS005G020082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 2 q11EdgeS005G020082P01LogP2 q11EdgeS005G020082P01LogP3 q11EdgeS005G020082P01LogP2_exact hBridge19
theorem q11EdgeS005G020082P01LogP4_exact : (q11EdgeS005G020082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P01LogP4 := by
  have hBridge1 : q11EdgeS005G020082P01LogP4 = N3.frac (114560566496241612876825899957913195351224414372174750691210601693779456297947444459615521) (328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881) := by simp only [q11EdgeS005G020082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P01LogP3 = N3.frac (6226964135664803249758637856988405202959033800541408885179800921209) (77176080654956846127124121586821082387619420338756222702628574333049021561) := by simp only [q11EdgeS005G020082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge10 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge9.trans hBridge8
  have hInt11 : (77176080654956846127124121586821082387619420338756222702628574333049021561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6226964135664803249758637856988405202959033800541408885179800921209 : Int) * (18397499005992090196969 : Int) * (328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881 : Int) = (114560566496241612876825899957913195351224414372174750691210601693779456297947444459615521 : Int) * 77176080654956846127124121586821082387619420338756222702628574333049021561 * 4257561269104121135750121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P01LogP3 * (q11EdgeS005G020082P01LogY ^ 2)) = N3.frac (114560566496241612876825899957913195351224414372174750691210601693779456297947444459615521) (328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (114560566496241612876825899957913195351224414372174750691210601693779456297947444459615521 : Int) * 328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881 = (114560566496241612876825899957913195351224414372174750691210601693779456297947444459615521 : Int) * 328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P01LogP3 * (q11EdgeS005G020082P01LogY ^ 2)) = q11EdgeS005G020082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 3 q11EdgeS005G020082P01LogP3 q11EdgeS005G020082P01LogP4 q11EdgeS005G020082P01LogP3_exact hBridge19
theorem q11EdgeS005G020082P01LogP5_exact : (q11EdgeS005G020082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P01LogP5 := by
  have hBridge1 : q11EdgeS005G020082P01LogP5 = N3.frac (2107627908240495824121136245951122007175288579729993079917482629792890456662371758808745718004406754994899555849) (1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601) := by simp only [q11EdgeS005G020082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P01LogP4 = N3.frac (114560566496241612876825899957913195351224414372174750691210601693779456297947444459615521) (328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881) := by simp only [q11EdgeS005G020082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge10 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge9.trans hBridge8
  have hInt11 : (328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (114560566496241612876825899957913195351224414372174750691210601693779456297947444459615521 : Int) * (18397499005992090196969 : Int) * (1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601 : Int) = (2107627908240495824121136245951122007175288579729993079917482629792890456662371758808745718004406754994899555849 : Int) * 328581891897800082107773359415449663405408774495474614546846772173115632049366901851851856837358881 * 4257561269104121135750121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P01LogP4 * (q11EdgeS005G020082P01LogY ^ 2)) = N3.frac (2107627908240495824121136245951122007175288579729993079917482629792890456662371758808745718004406754994899555849) (1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2107627908240495824121136245951122007175288579729993079917482629792890456662371758808745718004406754994899555849 : Int) * 1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601 = (2107627908240495824121136245951122007175288579729993079917482629792890456662371758808745718004406754994899555849 : Int) * 1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P01LogP4 * (q11EdgeS005G020082P01LogY ^ 2)) = q11EdgeS005G020082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 4 q11EdgeS005G020082P01LogP4 q11EdgeS005G020082P01LogP5 q11EdgeS005G020082P01LogP4_exact hBridge19
theorem q11EdgeS005G020082P01LogP6_exact : (q11EdgeS005G020082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P01LogP6 := by
  have hBridge1 : q11EdgeS005G020082P01LogP6 = N3.frac (38775082346855710211598934044729762445202708367015493534812517259211827832977844854450012088811355360808770585979803455197605026021681) (5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721) := by simp only [q11EdgeS005G020082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P01LogP5 = N3.frac (2107627908240495824121136245951122007175288579729993079917482629792890456662371758808745718004406754994899555849) (1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601) := by simp only [q11EdgeS005G020082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge10 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge9.trans hBridge8
  have hInt11 : (1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2107627908240495824121136245951122007175288579729993079917482629792890456662371758808745718004406754994899555849 : Int) * (18397499005992090196969 : Int) * (5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721 : Int) = (38775082346855710211598934044729762445202708367015493534812517259211827832977844854450012088811355360808770585979803455197605026021681 : Int) * 1398957536673030855658398164761659217029819659031903378370115307845549188000086080979460970477223570968556272794746416174601 * 4257561269104121135750121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P01LogP5 * (q11EdgeS005G020082P01LogY ^ 2)) = N3.frac (38775082346855710211598934044729762445202708367015493534812517259211827832977844854450012088811355360808770585979803455197605026021681) (5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38775082346855710211598934044729762445202708367015493534812517259211827832977844854450012088811355360808770585979803455197605026021681 : Int) * 5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721 = (38775082346855710211598934044729762445202708367015493534812517259211827832977844854450012088811355360808770585979803455197605026021681 : Int) * 5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P01LogP5 * (q11EdgeS005G020082P01LogY ^ 2)) = q11EdgeS005G020082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01LogY ^ 2) 5 q11EdgeS005G020082P01LogP5 q11EdgeS005G020082P01LogP6 q11EdgeS005G020082P01LogP5_exact hBridge19
def q11EdgeS005G020082P01LogPositive : QI := ⟨((-144762303775 : Rat) / 1099511627776), ((-144762303773 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082P01LogPositive_exact : logPos q11EdgeS005G020082P01LogArgument q11EdgeS005G020082P01LogK = q11EdgeS005G020082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082P01LogArgument q11EdgeS005G020082P01LogK q11EdgeS005G020082P01LogDown q11EdgeS005G020082P01LogUp q11EdgeS005G020082P01LogY q11EdgeS005G020082P01LogH0 q11EdgeS005G020082P01LogP6 q11EdgeS005G020082P01LogPositive
    q11EdgeS005G020082P01LogDown_exact q11EdgeS005G020082P01LogUp_exact q11EdgeS005G020082P01LogY_exact q11EdgeS005G020082P01LogH0_exact q11EdgeS005G020082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P01LogDown = N3.frac (963874247213) (1099511627776) := by simp only [q11EdgeS005G020082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P01LogUp = N3.frac (481937123607) (549755813888) := by simp only [q11EdgeS005G020082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P01LogY = N3.frac (-135637380563) (2063385874989) := by simp only [q11EdgeS005G020082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082P01LogH0 = N3.frac (539376455125927549959883907328058375281119571581926630996016227092135058619006148689760098916773397234587361989914756667220332) (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385) := by simp only [q11EdgeS005G020082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P01LogP6 = N3.frac (38775082346855710211598934044729762445202708367015493534812517259211827832977844854450012088811355360808770585979803455197605026021681) (5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721) := by simp only [q11EdgeS005G020082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (963874247213 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2063385874989 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-135637380563 : Int) * 1 < (0 : Int) * 2063385874989 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G020082P01LogY) = N3.frac (135637380563) (2063385874989) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-135637380563) (2063385874989))
  have hInt18 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-135637380563 : Int) * (539376455125927549959883907328058375281119571581926630996016227092135058619006148689760098916773397234587361989914756667220332 : Int) * (1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765 : Int) = (-73159609510637327182274968921555278335884687439365302381151124731019353810100450214669954357946917344742097804496308818001305718855206916 : Int) * 2063385874989 * 538598651619116879428483293433238798556480568727282800672494393520536437380033141177092473633731074822894165025977370227221385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogH0) = N3.frac (-73159609510637327182274968921555278335884687439365302381151124731019353810100450214669954357946917344742097804496308818001305718855206916) (1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-73159609510637327182274968921555278335884687439365302381151124731019353810100450214669954357946917344742097804496308818001305718855206916 : Int) * (1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765 : Int) = (-146319219021274654364549937843110556671769374878730604762302249462038707620200900429339908715893834689484195608992617636002611437710413832 : Int) * 1 * 1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogH0)) = N3.frac (-146319219021274654364549937843110556671769374878730604762302249462038707620200900429339908715893834689484195608992617636002611437710413832) (1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12289830466634418880935610024226660203777940540321891771173746748965357460365265386957026831893491955964403070804407511170410839297301017014194030497343844231069 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (135637380563 : Int) * (38775082346855710211598934044729762445202708367015493534812517259211827832977844854450012088811355360808770585979803455197605026021681 : Int) * (12289830466634418880935610024226660203777940540321891771173746748965357460365265386957026831893491955964403070804407511170410839297301017014194030497343844231069 : Int) = (5259350600642131132420289873750147653272545188455184773098631492343720409212451544070607633750056361389849391438703113484579873280664263685986403 : Int) * 2063385874989 * 5956147425260404335477713043817805066277259650258554584380195415166123306883688318033459157702075481494282256391255278894799377923018790739442876721 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) = N3.frac (5259350600642131132420289873750147653272545188455184773098631492343720409212451544070607633750056361389849391438703113484579873280664263685986403) (12289830466634418880935610024226660203777940540321891771173746748965357460365265386957026831893491955964403070804407511170410839297301017014194030497343844231069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2063385874989 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-135637380563 : Int) * (-135637380563 : Int) * (4257561269104121135750121 : Int) = (18397499005992090196969 : Int) * 2063385874989 * 2063385874989 := by decide +kernel
  have hBridge37 : (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) = N3.frac (18397499005992090196969) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G020082P01LogY ^ 2) = (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogY) := pow_two q11EdgeS005G020082P01LogY
  have hBridge39 : (q11EdgeS005G020082P01LogY ^ 2) = N3.frac (18397499005992090196969) (4257561269104121135750121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4257561269104121135750121 - (18397499005992090196969 : Int) * 1) * (4257561269104121135750121 : Int) = (4239163770098129045553152 : Int) * 1 * 4257561269104121135750121 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2)) = N3.frac (4239163770098129045553152) (4257561269104121135750121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12289830466634418880935610024226660203777940540321891771173746748965357460365265386957026831893491955964403070804407511170410839297301017014194030497343844231069 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4257561269104121135750121 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (12236724444312561704150539545050655361122222174752037533121384489879816668680697039220487576863142859301590613252669168037947710926686211809726226927542891184128 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4239163770098129045553152 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (5259350600642131132420289873750147653272545188455184773098631492343720409212451544070607633750056361389849391438703113484579873280664263685986403 : Int) * 4257561269104121135750121 * (12236724444312561704150539545050655361122222174752037533121384489879816668680697039220487576863142859301590613252669168037947710926686211809726226927542891184128 : Int) = (5259350600642131132420289873750147653272545188455184773098631492343720409212451544070607633750056361389849391438703113484579873280664263685986403 : Int) * 12289830466634418880935610024226660203777940540321891771173746748965357460365265386957026831893491955964403070804407511170410839297301017014194030497343844231069 * (4239163770098129045553152 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) / ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2))) = N3.frac (5259350600642131132420289873750147653272545188455184773098631492343720409212451544070607633750056361389849391438703113484579873280664263685986403) (12236724444312561704150539545050655361122222174752037533121384489879816668680697039220487576863142859301590613252669168037947710926686211809726226927542891184128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (12236724444312561704150539545050655361122222174752037533121384489879816668680697039220487576863142859301590613252669168037947710926686211809726226927542891184128 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6118362222156280852075269772525327680561111087376018766560692244939908334340348519610243788431571429650795306626334584018973855463343105904863113463771445592064 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (5259350600642131132420289873750147653272545188455184773098631492343720409212451544070607633750056361389849391438703113484579873280664263685986403 : Int) * (6118362222156280852075269772525327680561111087376018766560692244939908334340348519610243788431571429650795306626334584018973855463343105904863113463771445592064 : Int) = (5259350600642131132420289873750147653272545188455184773098631492343720409212451544070607633750056361389849391438703113484579873280664263685986403 : Int) * 1 * 12236724444312561704150539545050655361122222174752037533121384489879816668680697039220487576863142859301590613252669168037947710926686211809726226927542891184128 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) / ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2)))) = N3.frac (5259350600642131132420289873750147653272545188455184773098631492343720409212451544070607633750056361389849391438703113484579873280664263685986403) (6118362222156280852075269772525327680561111087376018766560692244939908334340348519610243788431571429650795306626334584018973855463343105904863113463771445592064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G020082P01LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G020082P01LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G020082P01LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G020082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((481937123607 : Int) * 1099511627776 - (963874247213 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G020082P01LogUp - q11EdgeS005G020082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (963874247213 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (963874247213 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (963874247213 : Int) = (1 : Int) * 1099511627776 * (963874247213 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P01LogUp - q11EdgeS005G020082P01LogDown) / q11EdgeS005G020082P01LogDown) = N3.frac (1) (963874247213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6118362222156280852075269772525327680561111087376018766560692244939908334340348519610243788431571429650795306626334584018973855463343105904863113463771445592064 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-146319219021274654364549937843110556671769374878730604762302249462038707620200900429339908715893834689484195608992617636002611437710413832 : Int) * 6118362222156280852075269772525327680561111087376018766560692244939908334340348519610243788431571429650795306626334584018973855463343105904863113463771445592064 - (5259350600642131132420289873750147653272545188455184773098631492343720409212451544070607633750056361389849391438703113484579873280664263685986403 : Int) * 1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765) * (2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640 : Int) = (-310135566072022294505037624228396332218556314684283670509767833255884264426983158956190225948006942623438328531056961583948963291851779751651204584682189740764387 : Int) * 1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765 * 6118362222156280852075269772525327680561111087376018766560692244939908334340348519610243788431571429650795306626334584018973855463343105904863113463771445592064 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) / ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2))))) = N3.frac (-310135566072022294505037624228396332218556314684283670509767833255884264426983158956190225948006942623438328531056961583948963291851779751651204584682189740764387) (2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G020082P01LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-310135566072022294505037624228396332218556314684283670509767833255884264426983158956190225948006942623438328531056961583948963291851779751651204584682189740764387 : Int) * 1 + (0 : Int) * 2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640) * (2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640 : Int) = (-310135566072022294505037624228396332218556314684283670509767833255884264426983158956190225948006942623438328531056961583948963291851779751651204584682189740764387 : Int) * 2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) / ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2))))) + ((q11EdgeS005G020082P01LogK : Rat) * L2.lo)) = N3.frac (-310135566072022294505037624228396332218556314684283670509767833255884264426983158956190225948006942623438328531056961583948963291851779751651204584682189740764387) (2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6118362222156280852075269772525327680561111087376018766560692244939908334340348519610243788431571429650795306626334584018973855463343105904863113463771445592064 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-146319219021274654364549937843110556671769374878730604762302249462038707620200900429339908715893834689484195608992617636002611437710413832 : Int) * 6118362222156280852075269772525327680561111087376018766560692244939908334340348519610243788431571429650795306626334584018973855463343105904863113463771445592064 + (5259350600642131132420289873750147653272545188455184773098631492343720409212451544070607633750056361389849391438703113484579873280664263685986403 : Int) * 1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765) * (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 : Int) = (-103378522024006081601691709929141456198451175690196883549990907587869659493578018097158377453439336085186780329219563799972518496818132208382926157733050510411359 : Int) * 1111336850039007063819000214669911876215646768439720771782065321799568968984056489725513119111702606128156904911468877981208395234437439765 * 6118362222156280852075269772525327680561111087376018766560692244939908334340348519610243788431571429650795306626334584018973855463343105904863113463771445592064 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) / ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2))))) = N3.frac (-103378522024006081601691709929141456198451175690196883549990907587869659493578018097158377453439336085186780329219563799972518496818132208382926157733050510411359) (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (963874247213 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-103378522024006081601691709929141456198451175690196883549990907587869659493578018097158377453439336085186780329219563799972518496818132208382926157733050510411359 : Int) * 963874247213 + (1 : Int) * 785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880) * (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 : Int) = (-103378522023191463075695815885251862037738770195831323551879046568191647726714681207356485448099579052499212924129703005715223033351277030127130777381281776469599 : Int) * 785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 * 963874247213 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) / ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2))))) + ((q11EdgeS005G020082P01LogUp - q11EdgeS005G020082P01LogDown) / q11EdgeS005G020082P01LogDown)) = N3.frac (-103378522023191463075695815885251862037738770195831323551879046568191647726714681207356485448099579052499212924129703005715223033351277030127130777381281776469599) (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G020082P01LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-103378522023191463075695815885251862037738770195831323551879046568191647726714681207356485448099579052499212924129703005715223033351277030127130777381281776469599 : Int) * 1 + (0 : Int) * 785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880) * (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 : Int) = (-103378522023191463075695815885251862037738770195831323551879046568191647726714681207356485448099579052499212924129703005715223033351277030127130777381281776469599 : Int) * 785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) / ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2))))) + ((q11EdgeS005G020082P01LogUp - q11EdgeS005G020082P01LogDown) / q11EdgeS005G020082P01LogDown)) + ((q11EdgeS005G020082P01LogK : Rat) * L2.hi)) = N3.frac (-103378522023191463075695815885251862037738770195831323551879046568191647726714681207356485448099579052499212924129703005715223033351277030127130777381281776469599) (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640 : Nat) := by decide +kernel
  have hInt114 : (-144762303775 : Int) * 2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640 ≤ (-310135566072022294505037624228396332218556314684283670509767833255884264426983158956190225948006942623438328531056961583948963291851779751651204584682189740764387 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-310135566072022294505037624228396332218556314684283670509767833255884264426983158956190225948006942623438328531056961583948963291851779751651204584682189740764387 : Int) * 1099511627776 < ((-144762303775 : Int)+1) * 2355569455530168128048978862422251157016027768639767225125866514301864708721034180049943858546155000415556193051138814847304934353387095773372298683552006552944640 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) / ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2))))) + ((q11EdgeS005G020082P01LogK : Rat) * L2.lo))) = N3.frac (-144762303775) 1099511627776 := root129_rdn_cert (-144762303775 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 : Nat) := by decide +kernel
  have hInt118 : ((-144762303773 : Int)-1) * 785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 < (-103378522023191463075695815885251862037738770195831323551879046568191647726714681207356485448099579052499212924129703005715223033351277030127130777381281776469599 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-103378522023191463075695815885251862037738770195831323551879046568191647726714681207356485448099579052499212924129703005715223033351277030127130777381281776469599 : Int) * 1099511627776 ≤ (-144762303773 : Int) * 785189818510056042682992954140750385672009256213255741708622171433954902907011393349981286182051666805185397683712938282434978117795698591124099561184002184314880 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) / ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2))))) + ((q11EdgeS005G020082P01LogUp - q11EdgeS005G020082P01LogDown) / q11EdgeS005G020082P01LogDown)) + ((q11EdgeS005G020082P01LogK : Rat) * L2.hi))) = N3.frac (-144762303773) 1099511627776 := root129_rup_cert (-144762303773 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G020082P01LogPositive.lo = N3.frac (-144762303775) (1099511627776) := by simp only [q11EdgeS005G020082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G020082P01LogPositive.hi = N3.frac (-144762303773) (1099511627776) := by simp only [q11EdgeS005G020082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-144762303775 : Int) * 1099511627776 = (-144762303775 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) / ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2))))) + ((q11EdgeS005G020082P01LogK : Rat) * L2.lo))) = q11EdgeS005G020082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-144762303773 : Int) * 1099511627776 = (-144762303773 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G020082P01LogY * q11EdgeS005G020082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P01LogY) * q11EdgeS005G020082P01LogP6) / ((1 : Rat) - (q11EdgeS005G020082P01LogY ^ 2))))) + ((q11EdgeS005G020082P01LogUp - q11EdgeS005G020082P01LogDown) / q11EdgeS005G020082P01LogDown)) + ((q11EdgeS005G020082P01LogK : Rat) * L2.hi))) = q11EdgeS005G020082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G020082P01LogValue : QI := ⟨((-144762303775 : Rat) / 1099511627776), ((-144762303773 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082P01LogValue_exact : logI q11EdgeS005G020082P01LogArgument = q11EdgeS005G020082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082P01LogArgument q11EdgeS005G020082P01LogK q11EdgeS005G020082P01LogPositive q11EdgeS005G020082P01LogValue q11EdgeS005G020082P01LogK_exact q11EdgeS005G020082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P01LogArgument = N3.frac (121796835253313819992399384764205369235346769) (138936211829000457185736920023668382506250000) := by simp only [q11EdgeS005G020082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (138936211829000457185736920023668382506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 138936211829000457185736920023668382506250000 < (121796835253313819992399384764205369235346769 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P01LogPositive.lo = N3.frac (-144762303775) (1099511627776) := by simp only [q11EdgeS005G020082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082P01LogPositive.hi = N3.frac (-144762303773) (1099511627776) := by simp only [q11EdgeS005G020082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082P01LogValue.lo = N3.frac (-144762303775) (1099511627776) := by simp only [q11EdgeS005G020082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082P01LogValue.hi = N3.frac (-144762303773) (1099511627776) := by simp only [q11EdgeS005G020082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-144762303775 : Int) * 1099511627776 = (-144762303775 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P01LogPositive.lo = q11EdgeS005G020082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-144762303773 : Int) * 1099511627776 = (-144762303773 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082P01LogPositive.hi = q11EdgeS005G020082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082P01AtanMagnitude : Rat := ((200904265557246527863 : Rat) / 11034331548825000000000)
def q11EdgeS005G020082P01AtanReduced : Rat := ((200904265557246527863 : Rat) / 11034331548825000000000)
def q11EdgeS005G020082P01AtanRatio : Rat := ((200904265557246527863 : Rat) / 11034331548825000000000)
def q11EdgeS005G020082P01AtanDown : Rat := ((20019026533 : Rat) / 1099511627776)
def q11EdgeS005G020082P01AtanUp : Rat := ((10009513267 : Rat) / 549755813888)
def q11EdgeS005G020082P01AtanIndex : Nat := 0
theorem q11EdgeS005G020082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082P01AtanArgument = q11EdgeS005G020082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082P01AtanArgument = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (11034331548825000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 11034331548825000000000 ≤ (200904265557246527863 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G020082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082P01AtanMagnitude = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200904265557246527863 : Int) * 11034331548825000000000 = (200904265557246527863 : Int) * 11034331548825000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P01AtanArgument = q11EdgeS005G020082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082P01AtanMagnitude = q11EdgeS005G020082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G020082P01AtanMagnitude = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (11034331548825000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (200904265557246527863 : Int) * 1 ≤ (1 : Int) * 11034331548825000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082P01AtanReduced = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200904265557246527863 : Int) * 11034331548825000000000 = (200904265557246527863 : Int) * 11034331548825000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P01AtanMagnitude = q11EdgeS005G020082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082P01AtanIndex_exact : atIdx q11EdgeS005G020082P01AtanReduced = q11EdgeS005G020082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G020082P01AtanReduced = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11034331548825000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (200904265557246527863 : Int) * 8 < (1 : Int) * 11034331548825000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G020082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G020082P01AtanIndex]
theorem q11EdgeS005G020082P01AtanRatio_exact : (q11EdgeS005G020082P01AtanReduced - (q11EdgeS005G020082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082P01AtanReduced * ((q11EdgeS005G020082P01AtanIndex : Rat) / 4)) = q11EdgeS005G020082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G020082P01AtanReduced = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G020082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G020082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G020082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((200904265557246527863 : Int) * 1 - (0 : Int) * 11034331548825000000000) * (11034331548825000000000 : Int) = (200904265557246527863 : Int) * 11034331548825000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082P01AtanReduced - ((q11EdgeS005G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (200904265557246527863) (11034331548825000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (200904265557246527863 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11034331548825000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P01AtanReduced * ((q11EdgeS005G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082P01AtanReduced * ((q11EdgeS005G020082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (200904265557246527863 : Int) * 1 * (11034331548825000000000 : Int) = (200904265557246527863 : Int) * 11034331548825000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082P01AtanReduced - ((q11EdgeS005G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P01AtanReduced * ((q11EdgeS005G020082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (200904265557246527863) (11034331548825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082P01AtanRatio = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11034331548825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200904265557246527863 : Int) * 11034331548825000000000 = (200904265557246527863 : Int) * 11034331548825000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082P01AtanReduced - ((q11EdgeS005G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P01AtanReduced * ((q11EdgeS005G020082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082P01AtanDown_exact : rdn q11EdgeS005G020082P01AtanRatio = q11EdgeS005G020082P01AtanDown := by
  have hBridge1 : q11EdgeS005G020082P01AtanRatio = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11034331548825000000000 : Nat) := by decide +kernel
  have hInt3 : (20019026533 : Int) * 11034331548825000000000 ≤ (200904265557246527863 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (200904265557246527863 : Int) * 1099511627776 < ((20019026533 : Int)+1) * 11034331548825000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082P01AtanRatio) = N3.frac (20019026533) 1099511627776 := root129_rdn_cert (20019026533 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (20019026533 : Int) * 1099511627776 = (20019026533 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082P01AtanRatio) = q11EdgeS005G020082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082P01AtanUp_exact : rup q11EdgeS005G020082P01AtanRatio = q11EdgeS005G020082P01AtanUp := by
  have hBridge1 : q11EdgeS005G020082P01AtanRatio = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11034331548825000000000 : Nat) := by decide +kernel
  have hInt3 : ((20019026534 : Int)-1) * 11034331548825000000000 < (200904265557246527863 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (200904265557246527863 : Int) * 1099511627776 ≤ (20019026534 : Int) * 11034331548825000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082P01AtanRatio) = N3.frac (20019026534) 1099511627776 := root129_rup_cert (20019026534 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P01AtanUp = N3.frac (10009513267) (549755813888) := by simp only [q11EdgeS005G020082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (20019026534 : Int) * 549755813888 = (10009513267 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082P01AtanRatio) = q11EdgeS005G020082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082P01AtanH0 : Rat := ((813318847244334667108778017937802838239070510947669211389079684708610418625832793732190327916863636017652776562666156235063 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G020082P01AtanH1 : Rat := ((224234040030781733889887190978990734596096589535770351076061684898298328693275112414518551842810993 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G020082P01AtanH2 : Rat := ((111285014768541396490534873140980642992219831526069413652679878453680578983 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G020082P01AtanH3 : Rat := ((13150124220008611153768478861655712107482114257229 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G020082P01AtanH4 : Rat := ((1208597923904632754524285 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G020082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P01AtanP1 : Rat := ((400761423328958000089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082P01AtanP2 : Rat := ((160609718428652281554016899116554524007921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082P01AtanP3 : Rat := ((64366179357929864096931326031594178056393130361554028954704969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082P01AtanP4 : Rat := ((25795481653730968304637290350152718809723530813007750359765844780671032769270742241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082P01AtanP5 : Rat := ((10337833943005246173078167718330301795621925360577958167459319686304388536871715115962855685579974059449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082P01AtanP6 : Rat := ((4143005045137196531931297776561629737323354322520604800200824572037781523452795014717220300595162710305579098591841833290961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082P01AtanH6_exact : hsum (-q11EdgeS005G020082P01AtanDown ^ 2) 6 0 = q11EdgeS005G020082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge8 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (-400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082P01AtanH5_exact : hsum (-q11EdgeS005G020082P01AtanDown ^ 2) 5 1 = q11EdgeS005G020082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge8 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (-400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-400761423328958000089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH6)) = q11EdgeS005G020082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P01AtanDown ^ 2) 5 0 q11EdgeS005G020082P01AtanH6 q11EdgeS005G020082P01AtanH5 q11EdgeS005G020082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7cfd676ac2e8a37f : q11EdgeS005G020082P01AtanH4 = N3.frac (1208597923904632754524285) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanH4_exact : hsum (-q11EdgeS005G020082P01AtanDown ^ 2) 4 2 = q11EdgeS005G020082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge8 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (-400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P01AtanH4 = N3.frac (1208597923904632754524285) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cfd676ac2e8a37f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-400761423328958000089 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-36432856666268909099 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH5) = N3.frac (-36432856666268909099) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-36432856666268909099 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208597923904632754524285 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH5)) = N3.frac (1208597923904632754524285) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208597923904632754524285 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208597923904632754524285 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH5)) = q11EdgeS005G020082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P01AtanDown ^ 2) 4 1 q11EdgeS005G020082P01AtanH5 q11EdgeS005G020082P01AtanH4 q11EdgeS005G020082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e3ba954e872e65e : q11EdgeS005G020082P01AtanH3 = N3.frac (13150124220008611153768478861655712107482114257229) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanH3_exact : hsum (-q11EdgeS005G020082P01AtanDown ^ 2) 3 3 = q11EdgeS005G020082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge8 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (-400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P01AtanH3 = N3.frac (13150124220008611153768478861655712107482114257229) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e3ba954e872e65e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P01AtanH4 = N3.frac (1208597923904632754524285) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cfd676ac2e8a37f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-400761423328958000089 : Int) * (1208597923904632754524285 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-484359424216444294954947541547867060182661365 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH4) = N3.frac (-484359424216444294954947541547867060182661365) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-484359424216444294954947541547867060182661365 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13150124220008611153768478861655712107482114257229 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH4)) = N3.frac (13150124220008611153768478861655712107482114257229) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13150124220008611153768478861655712107482114257229 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13150124220008611153768478861655712107482114257229 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH4)) = q11EdgeS005G020082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P01AtanDown ^ 2) 3 2 q11EdgeS005G020082P01AtanH4 q11EdgeS005G020082P01AtanH3 q11EdgeS005G020082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5da017594297db9c : q11EdgeS005G020082P01AtanH2 = N3.frac (111285014768541396490534873140980642992219831526069413652679878453680578983) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanH2_exact : hsum (-q11EdgeS005G020082P01AtanDown ^ 2) 2 4 = q11EdgeS005G020082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge8 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (-400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P01AtanH2 = N3.frac (111285014768541396490534873140980642992219831526069413652679878453680578983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5da017594297db9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P01AtanH3 = N3.frac (13150124220008611153768478861655712107482114257229) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e3ba954e872e65e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-400761423328958000089 : Int) * (13150124220008611153768478861655712107482114257229 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-5270062499363254642573881164644700982330795418916141796262445550893381 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH3) = N3.frac (-5270062499363254642573881164644700982330795418916141796262445550893381) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-5270062499363254642573881164644700982330795418916141796262445550893381 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111285014768541396490534873140980642992219831526069413652679878453680578983 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH3)) = N3.frac (111285014768541396490534873140980642992219831526069413652679878453680578983) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111285014768541396490534873140980642992219831526069413652679878453680578983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111285014768541396490534873140980642992219831526069413652679878453680578983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH3)) = q11EdgeS005G020082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P01AtanDown ^ 2) 2 3 q11EdgeS005G020082P01AtanH3 q11EdgeS005G020082P01AtanH2 q11EdgeS005G020082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6299ff7e2372f6c5 : q11EdgeS005G020082P01AtanH1 = N3.frac (224234040030781733889887190978990734596096589535770351076061684898298328693275112414518551842810993) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanH1_exact : hsum (-q11EdgeS005G020082P01AtanDown ^ 2) 1 5 = q11EdgeS005G020082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge8 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (-400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P01AtanH1 = N3.frac (224234040030781733889887190978990734596096589535770351076061684898298328693275112414518551842810993) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6299ff7e2372f6c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P01AtanH2 = N3.frac (111285014768541396490534873140980642992219831526069413652679878453680578983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5da017594297db9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-400761423328958000089 : Int) * (111285014768541396490534873140980642992219831526069413652679878453680578983 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-44598740913824761590088168812237437187385311678189768377683923034742513692145337892467285529487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH2) = N3.frac (-44598740913824761590088168812237437187385311678189768377683923034742513692145337892467285529487) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-44598740913824761590088168812237437187385311678189768377683923034742513692145337892467285529487 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224234040030781733889887190978990734596096589535770351076061684898298328693275112414518551842810993 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH2)) = N3.frac (224234040030781733889887190978990734596096589535770351076061684898298328693275112414518551842810993) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224234040030781733889887190978990734596096589535770351076061684898298328693275112414518551842810993 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224234040030781733889887190978990734596096589535770351076061684898298328693275112414518551842810993 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH2)) = q11EdgeS005G020082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P01AtanDown ^ 2) 1 4 q11EdgeS005G020082P01AtanH2 q11EdgeS005G020082P01AtanH1 q11EdgeS005G020082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2cb710cb67f76885 : q11EdgeS005G020082P01AtanH0 = N3.frac (813318847244334667108778017937802838239070510947669211389079684708610418625832793732190327916863636017652776562666156235063) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanH0_exact : hsum (-q11EdgeS005G020082P01AtanDown ^ 2) 0 6 = q11EdgeS005G020082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge8 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (-400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P01AtanH0 = N3.frac (813318847244334667108778017937802838239070510947669211389079684708610418625832793732190327916863636017652776562666156235063) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2cb710cb67f76885
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P01AtanH1 = N3.frac (224234040030781733889887190978990734596096589535770351076061684898298328693275112414518551842810993) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6299ff7e2372f6c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-400761423328958000089 : Int) * (224234040030781733889887190978990734596096589535770351076061684898298328693275112414518551842810993 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-89864353041538632836521243145902174786813793536195152578012601693582309472182576147958366379780884656722608749304178377 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH1) = N3.frac (-89864353041538632836521243145902174786813793536195152578012601693582309472182576147958366379780884656722608749304178377) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-89864353041538632836521243145902174786813793536195152578012601693582309472182576147958366379780884656722608749304178377 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813318847244334667108778017937802838239070510947669211389079684708610418625832793732190327916863636017652776562666156235063 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH1)) = N3.frac (813318847244334667108778017937802838239070510947669211389079684708610418625832793732190327916863636017652776562666156235063) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813318847244334667108778017937802838239070510947669211389079684708610418625832793732190327916863636017652776562666156235063 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813318847244334667108778017937802838239070510947669211389079684708610418625832793732190327916863636017652776562666156235063 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P01AtanDown ^ 2)) * q11EdgeS005G020082P01AtanH1)) = q11EdgeS005G020082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P01AtanDown ^ 2) 0 5 q11EdgeS005G020082P01AtanH1 q11EdgeS005G020082P01AtanH0 q11EdgeS005G020082P01AtanH1_exact hBridge33
theorem q11EdgeS005G020082P01AtanP0_exact : (q11EdgeS005G020082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G020082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c1eaf0486c005d15 : q11EdgeS005G020082P01AtanP1 = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanP1_exact : (q11EdgeS005G020082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G020082P01AtanP1 = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1eaf0486c005d15
  have hBridge2 : q11EdgeS005G020082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge10 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (400761423328958000089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P01AtanP0 * (q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (400761423328958000089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (400761423328958000089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P01AtanP0 * (q11EdgeS005G020082P01AtanDown ^ 2)) = q11EdgeS005G020082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01AtanDown ^ 2) 0 q11EdgeS005G020082P01AtanP0 q11EdgeS005G020082P01AtanP1 q11EdgeS005G020082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_092120615e30abc0 : q11EdgeS005G020082P01AtanP2 = N3.frac (160609718428652281554016899116554524007921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanP2_exact : (q11EdgeS005G020082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G020082P01AtanP2 = N3.frac (160609718428652281554016899116554524007921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_092120615e30abc0
  have hBridge2 : q11EdgeS005G020082P01AtanP1 = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1eaf0486c005d15
  have hBridge3 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge10 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (400761423328958000089 : Int) * (400761423328958000089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (160609718428652281554016899116554524007921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P01AtanP1 * (q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (160609718428652281554016899116554524007921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (160609718428652281554016899116554524007921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (160609718428652281554016899116554524007921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P01AtanP1 * (q11EdgeS005G020082P01AtanDown ^ 2)) = q11EdgeS005G020082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01AtanDown ^ 2) 1 q11EdgeS005G020082P01AtanP1 q11EdgeS005G020082P01AtanP2 q11EdgeS005G020082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bc52067b388ff690 : q11EdgeS005G020082P01AtanP3 = N3.frac (64366179357929864096931326031594178056393130361554028954704969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanP3_exact : (q11EdgeS005G020082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G020082P01AtanP3 = N3.frac (64366179357929864096931326031594178056393130361554028954704969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc52067b388ff690
  have hBridge2 : q11EdgeS005G020082P01AtanP2 = N3.frac (160609718428652281554016899116554524007921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_092120615e30abc0
  have hBridge3 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge10 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (160609718428652281554016899116554524007921 : Int) * (400761423328958000089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (64366179357929864096931326031594178056393130361554028954704969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P01AtanP2 * (q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (64366179357929864096931326031594178056393130361554028954704969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64366179357929864096931326031594178056393130361554028954704969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (64366179357929864096931326031594178056393130361554028954704969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P01AtanP2 * (q11EdgeS005G020082P01AtanDown ^ 2)) = q11EdgeS005G020082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01AtanDown ^ 2) 2 q11EdgeS005G020082P01AtanP2 q11EdgeS005G020082P01AtanP3 q11EdgeS005G020082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_243f7fff45a732fe : q11EdgeS005G020082P01AtanP4 = N3.frac (25795481653730968304637290350152718809723530813007750359765844780671032769270742241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanP4_exact : (q11EdgeS005G020082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G020082P01AtanP4 = N3.frac (25795481653730968304637290350152718809723530813007750359765844780671032769270742241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_243f7fff45a732fe
  have hBridge2 : q11EdgeS005G020082P01AtanP3 = N3.frac (64366179357929864096931326031594178056393130361554028954704969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc52067b388ff690
  have hBridge3 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge10 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64366179357929864096931326031594178056393130361554028954704969 : Int) * (400761423328958000089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25795481653730968304637290350152718809723530813007750359765844780671032769270742241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P01AtanP3 * (q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (25795481653730968304637290350152718809723530813007750359765844780671032769270742241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25795481653730968304637290350152718809723530813007750359765844780671032769270742241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25795481653730968304637290350152718809723530813007750359765844780671032769270742241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P01AtanP3 * (q11EdgeS005G020082P01AtanDown ^ 2)) = q11EdgeS005G020082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01AtanDown ^ 2) 3 q11EdgeS005G020082P01AtanP3 q11EdgeS005G020082P01AtanP4 q11EdgeS005G020082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1ea85c4621a33db : q11EdgeS005G020082P01AtanP5 = N3.frac (10337833943005246173078167718330301795621925360577958167459319686304388536871715115962855685579974059449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanP5_exact : (q11EdgeS005G020082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G020082P01AtanP5 = N3.frac (10337833943005246173078167718330301795621925360577958167459319686304388536871715115962855685579974059449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1ea85c4621a33db
  have hBridge2 : q11EdgeS005G020082P01AtanP4 = N3.frac (25795481653730968304637290350152718809723530813007750359765844780671032769270742241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_243f7fff45a732fe
  have hBridge3 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge10 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25795481653730968304637290350152718809723530813007750359765844780671032769270742241 : Int) * (400761423328958000089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10337833943005246173078167718330301795621925360577958167459319686304388536871715115962855685579974059449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P01AtanP4 * (q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (10337833943005246173078167718330301795621925360577958167459319686304388536871715115962855685579974059449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10337833943005246173078167718330301795621925360577958167459319686304388536871715115962855685579974059449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10337833943005246173078167718330301795621925360577958167459319686304388536871715115962855685579974059449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P01AtanP4 * (q11EdgeS005G020082P01AtanDown ^ 2)) = q11EdgeS005G020082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01AtanDown ^ 2) 4 q11EdgeS005G020082P01AtanP4 q11EdgeS005G020082P01AtanP5 q11EdgeS005G020082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_93841b6e91fceef7 : q11EdgeS005G020082P01AtanP6 = N3.frac (4143005045137196531931297776561629737323354322520604800200824572037781523452795014717220300595162710305579098591841833290961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanP6_exact : (q11EdgeS005G020082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G020082P01AtanP6 = N3.frac (4143005045137196531931297776561629737323354322520604800200824572037781523452795014717220300595162710305579098591841833290961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93841b6e91fceef7
  have hBridge2 : q11EdgeS005G020082P01AtanP5 = N3.frac (10337833943005246173078167718330301795621925360577958167459319686304388536871715115962855685579974059449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1ea85c4621a33db
  have hBridge3 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019026533 : Int) * (20019026533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (400761423328958000089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P01AtanDown ^ 2) = (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanDown) := pow_two q11EdgeS005G020082P01AtanDown
  have hBridge10 : (q11EdgeS005G020082P01AtanDown ^ 2) = N3.frac (400761423328958000089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10337833943005246173078167718330301795621925360577958167459319686304388536871715115962855685579974059449 : Int) * (400761423328958000089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4143005045137196531931297776561629737323354322520604800200824572037781523452795014717220300595162710305579098591841833290961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P01AtanP5 * (q11EdgeS005G020082P01AtanDown ^ 2)) = N3.frac (4143005045137196531931297776561629737323354322520604800200824572037781523452795014717220300595162710305579098591841833290961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4143005045137196531931297776561629737323354322520604800200824572037781523452795014717220300595162710305579098591841833290961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4143005045137196531931297776561629737323354322520604800200824572037781523452795014717220300595162710305579098591841833290961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P01AtanP5 * (q11EdgeS005G020082P01AtanDown ^ 2)) = q11EdgeS005G020082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P01AtanDown ^ 2) 5 q11EdgeS005G020082P01AtanP5 q11EdgeS005G020082P01AtanP6 q11EdgeS005G020082P01AtanP5_exact hBridge19
def q11EdgeS005G020082P01AtanSeries : QI := ⟨((255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Rat) / (4095 * 2 ^ 520)), ((255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G020082P01AtanShifted : QI := ⟨((255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Rat) / (4095 * 2 ^ 520)), ((255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G020082P01AtanPositive : QI := ⟨((255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Rat) / (4095 * 2 ^ 520)), ((255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G020082P01AtanValue : QI := ⟨((2502101857 : Rat) / 137438953472), ((10008407429 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6e7c0a65448445e9 : q11EdgeS005G020082P01AtanSeries.lo = N3.frac (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2db73c5c25a6818 : q11EdgeS005G020082P01AtanSeries.hi = N3.frac (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanSeries_exact : atser q11EdgeS005G020082P01AtanRatio = q11EdgeS005G020082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082P01AtanRatio q11EdgeS005G020082P01AtanDown q11EdgeS005G020082P01AtanUp q11EdgeS005G020082P01AtanH0 q11EdgeS005G020082P01AtanP6 q11EdgeS005G020082P01AtanSeries
    q11EdgeS005G020082P01AtanDown_exact q11EdgeS005G020082P01AtanUp_exact q11EdgeS005G020082P01AtanH0_exact q11EdgeS005G020082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P01AtanDown = N3.frac (20019026533) (1099511627776) := by simp only [q11EdgeS005G020082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P01AtanUp = N3.frac (10009513267) (549755813888) := by simp only [q11EdgeS005G020082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P01AtanH0 = N3.frac (813318847244334667108778017937802838239070510947669211389079684708610418625832793732190327916863636017652776562666156235063) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2cb710cb67f76885
  have hBridge7 : q11EdgeS005G020082P01AtanP6 = N3.frac (4143005045137196531931297776561629737323354322520604800200824572037781523452795014717220300595162710305579098591841833290961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93841b6e91fceef7
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (20019026533 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G020082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (20019026533 : Int) * (813318847244334667108778017937802838239070510947669211389079684708610418625832793732190327916863636017652776562666156235063 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (16281851582773309634782349538304024962430659555919256917305171994632946344030784096946234270773663747580245390389134318890849581926579 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanH0) = N3.frac (16281851582773309634782349538304024962430659555919256917305171994632946344030784096946234270773663747580245390389134318890849581926579) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20019026533 : Int) * (4143005045137196531931297776561629737323354322520604800200824572037781523452795014717220300595162710305579098591841833290961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (82938927924954399997968231922111171221198050583100226934427470836102718196458665172634158689620797989059580512640304597991110968068213 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanP6) = N3.frac (82938927924954399997968231922111171221198050583100226934427470836102718196458665172634158689620797989059580512640304597991110968068213) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (82938927924954399997968231922111171221198050583100226934427470836102718196458665172634158689620797989059580512640304597991110968068213 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (82938927924954399997968231922111171221198050583100226934427470836102718196458665172634158689620797989059580512640304597991110968068213 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanP6) / (13 : Rat)) = N3.frac (82938927924954399997968231922111171221198050583100226934427470836102718196458665172634158689620797989059580512640304597991110968068213) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((16281851582773309634782349538304024962430659555919256917305171994632946344030784096946234270773663747580245390389134318890849581926579 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (82938927924954399997968231922111171221198050583100226934427470836102718196458665172634158689620797989059580512640304597991110968068213 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanH0) - ((q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanP6) / (13 : Rat))) = N3.frac (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((16281851582773309634782349538304024962430659555919256917305171994632946344030784096946234270773663747580245390389134318890849581926579 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (82938927924954399997968231922111171221198050583100226934427470836102718196458665172634158689620797989059580512640304597991110968068213 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (255886160004123618353543343986753953194206322323845462396044902351443871438623479166579484305892711680407898201199392125630522238913490485882941459125229561847 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanH0) + ((q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanP6) / (13 : Rat))) = N3.frac (255886160004123618353543343986753953194206322323845462396044902351443871438623479166579484305892711680407898201199392125630522238913490485882941459125229561847) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((10009513267 : Int) * 1099511627776 - (20019026533 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G020082P01AtanUp - q11EdgeS005G020082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((255886160004123618353543343986753953194206322323845462396044902351443871438623479166579484305892711680407898201199392125630522238913490485882941459125229561847 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanH0) + ((q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P01AtanUp - q11EdgeS005G020082P01AtanDown)) = N3.frac (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G020082P01AtanSeries.lo = N3.frac (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e7c0a65448445e9
  have hBridge52 : q11EdgeS005G020082P01AtanSeries.hi = N3.frac (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2db73c5c25a6818
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanH0) - ((q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanP6) / (13 : Rat))) = q11EdgeS005G020082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanH0) + ((q11EdgeS005G020082P01AtanDown * q11EdgeS005G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P01AtanUp - q11EdgeS005G020082P01AtanDown)) = q11EdgeS005G020082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_60a434271102bfd4 : q11EdgeS005G020082P01AtanShifted.lo = N3.frac (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d60aa7d6e5438cce : q11EdgeS005G020082P01AtanShifted.hi = N3.frac (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanShifted_exact : atanS q11EdgeS005G020082P01AtanReduced = q11EdgeS005G020082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082P01AtanReduced q11EdgeS005G020082P01AtanRatio q11EdgeS005G020082P01AtanIndex q11EdgeS005G020082P01AtanSeries q11EdgeS005G020082P01AtanShifted
    q11EdgeS005G020082P01AtanIndex_exact q11EdgeS005G020082P01AtanRatio_exact q11EdgeS005G020082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P01AtanSeries.lo = N3.frac (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e7c0a65448445e9
  have hBridge5 : q11EdgeS005G020082P01AtanSeries.hi = N3.frac (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2db73c5c25a6818
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G020082P01AtanSeries.lo) = N3.frac (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G020082P01AtanSeries.hi) = N3.frac (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G020082P01AtanShifted.lo = N3.frac (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60a434271102bfd4
  have hBridge17 : q11EdgeS005G020082P01AtanShifted.hi = N3.frac (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d60aa7d6e5438cce
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G020082P01AtanSeries.lo) = q11EdgeS005G020082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G020082P01AtanSeries.hi) = q11EdgeS005G020082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G020082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_00089e41117e5cf7 : q11EdgeS005G020082P01AtanPositive.lo = N3.frac (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_507490b55ec4d813 : q11EdgeS005G020082P01AtanPositive.hi = N3.frac (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P01AtanPositive_exact : atanP q11EdgeS005G020082P01AtanMagnitude = q11EdgeS005G020082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082P01AtanMagnitude q11EdgeS005G020082P01AtanReduced q11EdgeS005G020082P01AtanShifted q11EdgeS005G020082P01AtanPositive
    q11EdgeS005G020082P01AtanReduced_exact q11EdgeS005G020082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P01AtanMagnitude = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (11034331548825000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (200904265557246527863 : Int) * 1 ≤ (1 : Int) * 11034331548825000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P01AtanShifted.lo = N3.frac (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60a434271102bfd4
  have hBridge10 : q11EdgeS005G020082P01AtanShifted.hi = N3.frac (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d60aa7d6e5438cce
  have hBridge11 : q11EdgeS005G020082P01AtanPositive.lo = N3.frac (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00089e41117e5cf7
  have hBridge12 : q11EdgeS005G020082P01AtanPositive.hi = N3.frac (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_507490b55ec4d813
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt15 : (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G020082P01AtanShifted.lo = q11EdgeS005G020082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G020082P01AtanShifted.hi = q11EdgeS005G020082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G020082P01AtanValue_exact : atanI q11EdgeS005G020082P01AtanArgument = q11EdgeS005G020082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082P01AtanArgument q11EdgeS005G020082P01AtanMagnitude q11EdgeS005G020082P01AtanPositive q11EdgeS005G020082P01AtanValue
    q11EdgeS005G020082P01AtanMagnitude_exact q11EdgeS005G020082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P01AtanArgument = N3.frac (200904265557246527863) (11034331548825000000000) := by simp only [q11EdgeS005G020082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (11034331548825000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 11034331548825000000000 ≤ (200904265557246527863 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G020082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P01AtanPositive.lo = N3.frac (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00089e41117e5cf7
  have hBridge10 : q11EdgeS005G020082P01AtanPositive.hi = N3.frac (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_507490b55ec4d813
  have hInt11 : 0 < ((4095 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (20016814856 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) ≤ (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8141111298247291882952905600545715465630560890112891651467872919716047411841536286898185142539106917501885423212714555991512029072466252243210992285611313856512 rfl
  have hInt13 : (255886160004123618353491092462161231922207602337734532358175547579576518295654789859952739593428942721349138681224931022897414703190527093986207059215346587657 : Int) * 1099511627776 < ((20016814856 : Int)+1) * ((4095 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5914561910870131508472536285573437146728607886930526174267291012966352256165164479822755721715221283814128774361342500839495241356953575963034330640446765662207 rfl
  have hBridge14 : (rdn q11EdgeS005G020082P01AtanPositive.lo) = N3.frac (20016814856) 1099511627776 := root129_rdn_cert (20016814856 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4095 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt16 : ((20016814858 : Int)-1) * ((4095 * 2 ^ 520 : Nat) : Int) < (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8141111298304743041811626261762489326547813687755879239510579505094180640371913149355224826137784698140341536227189585081119577079302900386860968946926408957951 rfl
  have hInt17 : (255886160016907178667087332174261593850209338345885971790257959214212119188289376437046424520285365172452897823098883408572682359670349946289626987454487832567 : Int) * 1099511627776 ≤ (20016814858 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5914561910812680349613815624356663285811355089287538586224584427588219027634787617365716038116543503175672661346867471749887693350116927819384353979131670560768 rfl
  have hBridge18 : (rup q11EdgeS005G020082P01AtanPositive.hi) = N3.frac (20016814858) 1099511627776 := root129_rup_cert (20016814858 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G020082P01AtanValue.lo = N3.frac (2502101857) (137438953472) := by simp only [q11EdgeS005G020082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G020082P01AtanValue.hi = N3.frac (10008407429) (549755813888) := by simp only [q11EdgeS005G020082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (20016814856 : Int) * 137438953472 = (2502101857 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G020082P01AtanPositive.lo) = q11EdgeS005G020082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (20016814858 : Int) * 549755813888 = (10008407429 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G020082P01AtanPositive.hi) = q11EdgeS005G020082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G020082P01 : EV := ⟨⟨((-1235762919 : Rat) / 1099511627776), ((-308940729 : Rat) / 274877906944)⟩, ⟨((-144762303775 : Rat) / 2199023255552), ((-144762303773 : Rat) / 2199023255552)⟩, ⟨((2502101857 : Rat) / 137438953472), ((10008407429 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G020082P01AtU_exact : edge q11EdgeS005G020082P01U q11EdgeS005G020082Y = q11EdgeS005G020082P01 := by
  refine q11Edge082_exact q11EdgeS005G020082P01U q11EdgeS005G020082Y q11EdgeS005G020082P01LogArgument q11EdgeS005G020082P01AtanArgument q11EdgeS005G020082P01LogValue q11EdgeS005G020082P01AtanValue q11EdgeS005G020082P01
    q11EdgeS005G020082P01LogArgument_exact q11EdgeS005G020082P01AtanArgument_exact q11EdgeS005G020082P01LogValue_exact q11EdgeS005G020082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P01U = N3.frac (200904265557246527863) (11787120591094351622500) := by simp only [q11EdgeS005G020082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (11787120591094351622500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 11787120591094351622500 ≤ (200904265557246527863 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G020082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082P01LogValue.lo = N3.frac (-144762303775) (1099511627776) := by simp only [q11EdgeS005G020082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082P01LogValue.hi = N3.frac (-144762303773) (1099511627776) := by simp only [q11EdgeS005G020082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-144762303775 : Int) * (2199023255552 : Int) = (-144762303775 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.lo) = N3.frac (-144762303775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-144762303773 : Int) * (2199023255552 : Int) = (-144762303773 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.hi) = N3.frac (-144762303773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082P01AtanValue.lo = N3.frac (2502101857) (137438953472) := by simp only [q11EdgeS005G020082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082P01AtanValue.hi = N3.frac (10008407429) (549755813888) := by simp only [q11EdgeS005G020082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-144762303775 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2343785559327 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.lo) - (1 : Rat)) = N3.frac (-2343785559327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (200904265557246527863 : Int) * (-2343785559327 : Int) * (25920152295812315683308563333120000 : Int) = (-470876516420271194645410145028201 : Int) * 11787120591094351622500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.lo) - (1 : Rat))) = N3.frac (-470876516420271194645410145028201) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5062529745275842906896203776 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (2502101857 : Int) * (5062529745275842906896203776 : Int) = (86278192059589745837578125 : Int) * 4714848236437740649 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082P01AtanValue.lo) = N3.frac (86278192059589745837578125) (5062529745275842906896203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5062529745275842906896203776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-470876516420271194645410145028201 : Int) * 5062529745275842906896203776 + (86278192059589745837578125 : Int) * 25920152295812315683308563333120000) * (25920152295812315683308563333120000 : Int) = (-29132173075171695957010145028201 : Int) * 25920152295812315683308563333120000 * 5062529745275842906896203776 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P01AtanValue.lo)) = N3.frac (-29132173075171695957010145028201) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-144762303773 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2343785559325 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.hi) - (1 : Rat)) = N3.frac (-2343785559325) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (200904265557246527863 : Int) * (-2343785559325 : Int) * (1036806091832492627332342533324800 : Int) = (-18835060656794775444571826078899 : Int) * 11787120591094351622500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.hi) - (1 : Rat))) = N3.frac (-18835060656794775444571826078899) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (10008407429 : Int) * (20250118981103371627584815104 : Int) = (345112768272841269440390625 : Int) * 4714848236437740649 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082P01AtanValue.hi) = N3.frac (345112768272841269440390625) (20250118981103371627584815104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1036806091832492627332342533324800 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-18835060656794775444571826078899 : Int) * 20250118981103371627584815104 + (345112768272841269440390625 : Int) * 1036806091832492627332342533324800) * (1036806091832492627332342533324800 : Int) = (-1165286921225302449223826078899 : Int) * 1036806091832492627332342533324800 * 20250118981103371627584815104 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P01AtanValue.hi)) = N3.frac (-1165286921225302449223826078899) (1036806091832492627332342533324800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25920152295812315683308563333120000 : Nat) := by decide +kernel
  have hInt79 : (-1235762919 : Int) * 25920152295812315683308563333120000 ≤ (-29132173075171695957010145028201 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-29132173075171695957010145028201 : Int) * 1099511627776 < ((-1235762919 : Int)+1) * 25920152295812315683308563333120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P01AtanValue.lo))) = N3.frac (-1235762919) 1099511627776 := root129_rdn_cert (-1235762919 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1036806091832492627332342533324800 : Nat) := by decide +kernel
  have hInt83 : ((-1235762916 : Int)-1) * 1036806091832492627332342533324800 < (-1165286921225302449223826078899 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1165286921225302449223826078899 : Int) * 1099511627776 ≤ (-1235762916 : Int) * 1036806091832492627332342533324800 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P01AtanValue.hi))) = N3.frac (-1235762916) 1099511627776 := root129_rup_cert (-1235762916 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082P01.g.lo = N3.frac (-1235762919) (1099511627776) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-1235762919 : Int) * 1099511627776 = (-1235762919 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P01AtanValue.lo))) = q11EdgeS005G020082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082P01.g.hi = N3.frac (-308940729) (274877906944) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-1235762916 : Int) * 274877906944 = (-308940729 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P01AtanValue.hi))) = q11EdgeS005G020082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082P01.l.lo = N3.frac (-144762303775) (2199023255552) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-144762303775 : Int) * 2199023255552 = (-144762303775 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.lo) = q11EdgeS005G020082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082P01.l.hi = N3.frac (-144762303773) (2199023255552) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-144762303773 : Int) * 2199023255552 = (-144762303773 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P01LogValue.hi) = q11EdgeS005G020082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082P01.a.lo = N3.frac (2502101857) (137438953472) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2502101857 : Int) * 137438953472 = (2502101857 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082P01AtanValue.lo = q11EdgeS005G020082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082P01.a.hi = N3.frac (10008407429) (549755813888) := by simp only [q11EdgeS005G020082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (10008407429 : Int) * 549755813888 = (10008407429 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082P01AtanValue.hi = q11EdgeS005G020082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082P01_exact : edge (q11EdgeS005G020082X - pinnedEdge 1) q11EdgeS005G020082Y = q11EdgeS005G020082P01 := by
  rw [q11EdgeS005G020082P01U_exact]
  exact q11EdgeS005G020082P01AtU_exact

end Li2Lean.P0.Q11Data
end
