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

def q11EdgeS005G020082P05U : Rat := ((-5692656029989929283387 : Rat) / 11787120591094351622500)
def q11EdgeS005G020082P05LogArgument : Rat := ((154162805405175426007573895166553099354191769 : Rat) / 138936211829000457185736920023668382506250000)
def q11EdgeS005G020082P05AtanArgument : Rat := ((-437896617691533021799 : Rat) / 848794734525000000000)
theorem q11EdgeS005G020082P05U_exact : q11EdgeS005G020082X - pinnedEdge 5 = q11EdgeS005G020082P05U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 32 - (28 : Int) * 23574241182188703245000) * (11787120591094351622500 : Int) = (-5692656029989929283387 : Int) * 23574241182188703245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X - pinnedEdge 5) = N3.frac (-5692656029989929283387) (11787120591094351622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082P05U = N3.frac (-5692656029989929283387) (11787120591094351622500) := by simp only [q11EdgeS005G020082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-5692656029989929283387 : Int) * 11787120591094351622500 = (-5692656029989929283387 : Int) * 11787120591094351622500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X - pinnedEdge 5) = q11EdgeS005G020082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082P05LogArgument_exact : q11EdgeS005G020082P05U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082P05LogArgument := by
  have hBridge1 : q11EdgeS005G020082P05U = N3.frac (-5692656029989929283387) (11787120591094351622500) := by simp only [q11EdgeS005G020082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5692656029989929283387 : Int) * (-5692656029989929283387 : Int) * (138936211829000457185736920023668382506250000 : Int) = (32406332675780702648693270166553099354191769 : Int) * 11787120591094351622500 * 11787120591094351622500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P05U * q11EdgeS005G020082P05U) = N3.frac (32406332675780702648693270166553099354191769) (138936211829000457185736920023668382506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05U ^ 2) = (q11EdgeS005G020082P05U * q11EdgeS005G020082P05U) := pow_two q11EdgeS005G020082P05U
  have hBridge8 : (q11EdgeS005G020082P05U ^ 2) = N3.frac (32406332675780702648693270166553099354191769) (138936211829000457185736920023668382506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32406332675780702648693270166553099354191769 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 138936211829000457185736920023668382506250000) * (138936211829000457185736920023668382506250000 : Int) = (154162805405175426007573895166553099354191769 : Int) * 138936211829000457185736920023668382506250000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082P05U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (154162805405175426007573895166553099354191769) (138936211829000457185736920023668382506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082P05LogArgument = N3.frac (154162805405175426007573895166553099354191769) (138936211829000457185736920023668382506250000) := by simp only [q11EdgeS005G020082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (154162805405175426007573895166553099354191769 : Int) * 138936211829000457185736920023668382506250000 = (154162805405175426007573895166553099354191769 : Int) * 138936211829000457185736920023668382506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082P05U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082P05AtanArgument_exact : q11EdgeS005G020082P05U / q11EdgeS005G020082Y = q11EdgeS005G020082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G020082P05U = N3.frac (-5692656029989929283387) (11787120591094351622500) := by simp only [q11EdgeS005G020082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (848794734525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5692656029989929283387 : Int) * 4714848236437740649 * (848794734525000000000 : Int) = (-437896617691533021799 : Int) * 11787120591094351622500 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P05U / q11EdgeS005G020082Y) = N3.frac (-437896617691533021799) (848794734525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082P05AtanArgument = N3.frac (-437896617691533021799) (848794734525000000000) := by simp only [q11EdgeS005G020082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (848794734525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (848794734525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-437896617691533021799 : Int) * 848794734525000000000 = (-437896617691533021799 : Int) * 848794734525000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P05U / q11EdgeS005G020082Y) = q11EdgeS005G020082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082P05LogK : Int := 0
def q11EdgeS005G020082P05LogDown : Rat := ((610005825271 : Rat) / 549755813888)
def q11EdgeS005G020082P05LogUp : Rat := ((1220011650543 : Rat) / 1099511627776)
def q11EdgeS005G020082P05LogY : Rat := ((60250011383 : Rat) / 1159761639159)
theorem q11EdgeS005G020082P05LogK_exact : logRed q11EdgeS005G020082P05LogArgument = q11EdgeS005G020082P05LogK := by
  have hBridge1 : q11EdgeS005G020082P05LogArgument = N3.frac (154162805405175426007573895166553099354191769) (138936211829000457185736920023668382506250000) := by simp only [q11EdgeS005G020082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (138936211829000457185736920023668382506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-5680062789536755620154260412985309127767671 : Int) * 154162805405175426007573895166553099354191769 + (6302564342190849269554943486107236936105986 : Int) * 138936211829000457185736920023668382506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082P05LogArgument.num = (154162805405175426007573895166553099354191769 : Int) ∧ q11EdgeS005G020082P05LogArgument.den = (138936211829000457185736920023668382506250000 : Nat) := N3.canonical hInt2 (-5680062789536755620154260412985309127767671) (6302564342190849269554943486107236936105986) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 154162805405175426007573895166553099354191769 := by decide +kernel
  have hInt6 : (154162805405175426007573895166553099354191769 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 154162805405175426007573895166553099354191769 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (154162805405175426007573895166553099354191769 : Int) * 1 * (138936211829000457185736920023668382506250000 : Int) = (154162805405175426007573895166553099354191769 : Int) * 138936211829000457185736920023668382506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P05LogArgument / pow2z (0 : Int)) = N3.frac (154162805405175426007573895166553099354191769) (138936211829000457185736920023668382506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (154162805405175426007573895166553099354191769 : Int) * 3 ≤ (4 : Int) * 138936211829000457185736920023668382506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (138936211829000457185736920023668382506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 138936211829000457185736920023668382506250000 ≤ (154162805405175426007573895166553099354191769 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 154162805405175426007573895166553099354191769 : Int) - (Nat.log2 138936211829000457185736920023668382506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G020082P05LogDown_exact : rdn (q11EdgeS005G020082P05LogArgument / pow2z q11EdgeS005G020082P05LogK) = q11EdgeS005G020082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P05LogArgument = N3.frac (154162805405175426007573895166553099354191769) (138936211829000457185736920023668382506250000) := by simp only [q11EdgeS005G020082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (154162805405175426007573895166553099354191769 : Int) * 1 * (138936211829000457185736920023668382506250000 : Int) = (154162805405175426007573895166553099354191769 : Int) * 138936211829000457185736920023668382506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P05LogArgument / pow2z q11EdgeS005G020082P05LogK) = N3.frac (154162805405175426007573895166553099354191769) (138936211829000457185736920023668382506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138936211829000457185736920023668382506250000 : Nat) := by decide +kernel
  have hInt17 : (1220011650542 : Int) * 138936211829000457185736920023668382506250000 ≤ (154162805405175426007573895166553099354191769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (154162805405175426007573895166553099354191769 : Int) * 1099511627776 < ((1220011650542 : Int)+1) * 138936211829000457185736920023668382506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082P05LogArgument / pow2z q11EdgeS005G020082P05LogK)) = N3.frac (1220011650542) 1099511627776 := root129_rdn_cert (1220011650542 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P05LogDown = N3.frac (610005825271) (549755813888) := by simp only [q11EdgeS005G020082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1220011650542 : Int) * 549755813888 = (610005825271 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082P05LogArgument / pow2z q11EdgeS005G020082P05LogK)) = q11EdgeS005G020082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P05LogUp_exact : rup (q11EdgeS005G020082P05LogArgument / pow2z q11EdgeS005G020082P05LogK) = q11EdgeS005G020082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P05LogArgument = N3.frac (154162805405175426007573895166553099354191769) (138936211829000457185736920023668382506250000) := by simp only [q11EdgeS005G020082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (138936211829000457185736920023668382506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (154162805405175426007573895166553099354191769 : Int) * 1 * (138936211829000457185736920023668382506250000 : Int) = (154162805405175426007573895166553099354191769 : Int) * 138936211829000457185736920023668382506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P05LogArgument / pow2z q11EdgeS005G020082P05LogK) = N3.frac (154162805405175426007573895166553099354191769) (138936211829000457185736920023668382506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138936211829000457185736920023668382506250000 : Nat) := by decide +kernel
  have hInt17 : ((1220011650543 : Int)-1) * 138936211829000457185736920023668382506250000 < (154162805405175426007573895166553099354191769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (154162805405175426007573895166553099354191769 : Int) * 1099511627776 ≤ (1220011650543 : Int) * 138936211829000457185736920023668382506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082P05LogArgument / pow2z q11EdgeS005G020082P05LogK)) = N3.frac (1220011650543) 1099511627776 := root129_rup_cert (1220011650543 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P05LogUp = N3.frac (1220011650543) (1099511627776) := by simp only [q11EdgeS005G020082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1220011650543 : Int) * 1099511627776 = (1220011650543 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082P05LogArgument / pow2z q11EdgeS005G020082P05LogK)) = q11EdgeS005G020082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P05LogY_exact : logCoordinate q11EdgeS005G020082P05LogDown = q11EdgeS005G020082P05LogY := by
  have hBridge1 : q11EdgeS005G020082P05LogDown = N3.frac (610005825271) (549755813888) := by simp only [q11EdgeS005G020082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((610005825271 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (60250011383 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082P05LogDown - (1 : Rat)) = N3.frac (60250011383) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((610005825271 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1159761639159 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P05LogDown + (1 : Rat)) = N3.frac (1159761639159) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60250011383 : Int) * 549755813888 * (1159761639159 : Int) = (60250011383 : Int) * 549755813888 * (1159761639159 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082P05LogDown - (1 : Rat)) / (q11EdgeS005G020082P05LogDown + (1 : Rat))) = N3.frac (60250011383) (1159761639159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082P05LogDown = ((q11EdgeS005G020082P05LogDown - (1 : Rat)) / (q11EdgeS005G020082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082P05LogDown = N3.frac (60250011383) (1159761639159) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60250011383 : Int) * 1159761639159 = (60250011383 : Int) * 1159761639159 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082P05LogDown = q11EdgeS005G020082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082P05LogH0 : Rat := ((1696443035382708029383248699645434396432706870294960421098363362728285486735352728563772867132776836717333602291234435851212 : Rat) / 1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385)
def q11EdgeS005G020082P05LogH1 : Rat := ((420720267844827560797591619501140235314073575002000852948935564166137627367604822282538498775680843 : Rat) / 1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585)
def q11EdgeS005G020082P05LogH2 : Rat := ((187733303676432428094034199573000900912262085197792466486001233272165326432 : Rat) / 936856701652505601569110109856070453102715292707754209781323363727037180785)
def q11EdgeS005G020082P05LogH3 : Rat := ((19942533174581272173860028297614392578420121273495 : Rat) / 139304672638889045989109387783072722459622590277997)
def q11EdgeS005G020082P05LogH4 : Rat := ((1647576470128593378961588 : Rat) / 14795517656312475744500091)
def q11EdgeS005G020082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P05LogP1 : Rat := ((3630063871651629572689 : Rat) / 1345047059664770522227281)
def q11EdgeS005G020082P05LogP2 : Rat := ((13177363712270418579611635538240848734690721 : Rat) / 1809151592712844753105316724455489902073020652961)
def q11EdgeS005G020082P05LogP3 : Rat := ((47834671935526045752889642983635240281533141440792191855803318769 : Rat) / 2433394030266248315763922363262520657409650110929231713717723022667629041)
def q11EdgeS005G020082P05LogP4 : Rat := ((173642914405461226900123024597368271332797323877849902289507282917887917313271523499841 : Rat) / 3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521)
def q11EdgeS005G020082P05LogP5 : Rat := ((630334870151561102975973218819035722046825905697025876131586638372592421802479078903143576151344412589442449 : Rat) / 4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401)
def q11EdgeS005G020082P05LogP6 : Rat := ((2288155839179403096249829024897065816473537031274026446475522280224491632491886372747968893459250343564968480917186174034627675361 : Rat) / 5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681)
theorem q11EdgeS005G020082P05LogH6_exact : hsum (q11EdgeS005G020082P05LogY ^ 2) 6 0 = q11EdgeS005G020082P05LogH6 := by
  have hBridge1 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge8 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082P05LogH5_exact : hsum (q11EdgeS005G020082P05LogY ^ 2) 5 1 = q11EdgeS005G020082P05LogH5 := by
  have hBridge1 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge8 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3630063871651629572689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1345047059664770522227281 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH6)) = q11EdgeS005G020082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 5 0 q11EdgeS005G020082P05LogH6 q11EdgeS005G020082P05LogH5 q11EdgeS005G020082P05LogH6_exact hBridge32
theorem q11EdgeS005G020082P05LogH4_exact : hsum (q11EdgeS005G020082P05LogY ^ 2) 4 2 = q11EdgeS005G020082P05LogH4 := by
  have hBridge1 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge8 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P05LogH4 = N3.frac (1647576470128593378961588) (14795517656312475744500091) := by simp only [q11EdgeS005G020082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14795517656312475744500091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3630063871651629572689 : Int) * (1 : Int) * (14795517656312475744500091 : Int) = (3630063871651629572689 : Int) * 1345047059664770522227281 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH5) = N3.frac (3630063871651629572689) (14795517656312475744500091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14795517656312475744500091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14795517656312475744500091 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14795517656312475744500091 + (3630063871651629572689 : Int) * 9) * (14795517656312475744500091 : Int) = (1647576470128593378961588 : Int) * 9 * 14795517656312475744500091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH5)) = N3.frac (1647576470128593378961588) (14795517656312475744500091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14795517656312475744500091 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14795517656312475744500091 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1647576470128593378961588 : Int) * 14795517656312475744500091 = (1647576470128593378961588 : Int) * 14795517656312475744500091 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH5)) = q11EdgeS005G020082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 4 1 q11EdgeS005G020082P05LogH5 q11EdgeS005G020082P05LogH4 q11EdgeS005G020082P05LogH5_exact hBridge32
theorem q11EdgeS005G020082P05LogH3_exact : hsum (q11EdgeS005G020082P05LogY ^ 2) 3 3 = q11EdgeS005G020082P05LogH3 := by
  have hBridge1 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge8 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P05LogH3 = N3.frac (19942533174581272173860028297614392578420121273495) (139304672638889045989109387783072722459622590277997) := by simp only [q11EdgeS005G020082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P05LogH4 = N3.frac (1647576470128593378961588) (14795517656312475744500091) := by simp only [q11EdgeS005G020082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14795517656312475744500091 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19900667519841292284158483969010388922803227182571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3630063871651629572689 : Int) * (1647576470128593378961588 : Int) * (19900667519841292284158483969010388922803227182571 : Int) = (5980807819997127100220618372000522230984870132 : Int) * 1345047059664770522227281 * 14795517656312475744500091 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH4) = N3.frac (5980807819997127100220618372000522230984870132) (19900667519841292284158483969010388922803227182571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19900667519841292284158483969010388922803227182571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (139304672638889045989109387783072722459622590277997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19900667519841292284158483969010388922803227182571 + (5980807819997127100220618372000522230984870132 : Int) * 7) * (139304672638889045989109387783072722459622590277997 : Int) = (19942533174581272173860028297614392578420121273495 : Int) * 7 * 19900667519841292284158483969010388922803227182571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH4)) = N3.frac (19942533174581272173860028297614392578420121273495) (139304672638889045989109387783072722459622590277997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139304672638889045989109387783072722459622590277997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (139304672638889045989109387783072722459622590277997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19942533174581272173860028297614392578420121273495 : Int) * 139304672638889045989109387783072722459622590277997 = (19942533174581272173860028297614392578420121273495 : Int) * 139304672638889045989109387783072722459622590277997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH4)) = q11EdgeS005G020082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 3 2 q11EdgeS005G020082P05LogH4 q11EdgeS005G020082P05LogH3 q11EdgeS005G020082P05LogH4_exact hBridge32
theorem q11EdgeS005G020082P05LogH2_exact : hsum (q11EdgeS005G020082P05LogY ^ 2) 2 4 = q11EdgeS005G020082P05LogH2 := by
  have hBridge1 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge8 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P05LogH2 = N3.frac (187733303676432428094034199573000900912262085197792466486001233272165326432) (936856701652505601569110109856070453102715292707754209781323363727037180785) := by simp only [q11EdgeS005G020082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P05LogH3 = N3.frac (19942533174581272173860028297614392578420121273495) (139304672638889045989109387783072722459622590277997) := by simp only [q11EdgeS005G020082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (139304672638889045989109387783072722459622590277997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (187371340330501120313822021971214090620543058541550841956264672745407436157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3630063871651629572689 : Int) * (19942533174581272173860028297614392578420121273495 : Int) * (187371340330501120313822021971214090620543058541550841956264672745407436157 : Int) = (72392669186261556042435520357362058343805331248324905947312105351578055 : Int) * 1345047059664770522227281 * 139304672638889045989109387783072722459622590277997 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH3) = N3.frac (72392669186261556042435520357362058343805331248324905947312105351578055) (187371340330501120313822021971214090620543058541550841956264672745407436157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (187371340330501120313822021971214090620543058541550841956264672745407436157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (936856701652505601569110109856070453102715292707754209781323363727037180785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 187371340330501120313822021971214090620543058541550841956264672745407436157 + (72392669186261556042435520357362058343805331248324905947312105351578055 : Int) * 5) * (936856701652505601569110109856070453102715292707754209781323363727037180785 : Int) = (187733303676432428094034199573000900912262085197792466486001233272165326432 : Int) * 5 * 187371340330501120313822021971214090620543058541550841956264672745407436157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH3)) = N3.frac (187733303676432428094034199573000900912262085197792466486001233272165326432) (936856701652505601569110109856070453102715292707754209781323363727037180785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (936856701652505601569110109856070453102715292707754209781323363727037180785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (936856701652505601569110109856070453102715292707754209781323363727037180785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (187733303676432428094034199573000900912262085197792466486001233272165326432 : Int) * 936856701652505601569110109856070453102715292707754209781323363727037180785 = (187733303676432428094034199573000900912262085197792466486001233272165326432 : Int) * 936856701652505601569110109856070453102715292707754209781323363727037180785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH3)) = q11EdgeS005G020082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 2 3 q11EdgeS005G020082P05LogH3 q11EdgeS005G020082P05LogH2 q11EdgeS005G020082P05LogH3_exact hBridge32
theorem q11EdgeS005G020082P05LogH1_exact : hsum (q11EdgeS005G020082P05LogY ^ 2) 1 5 = q11EdgeS005G020082P05LogH1 := by
  have hBridge1 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge8 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P05LogH1 = N3.frac (420720267844827560797591619501140235314073575002000852948935564166137627367604822282538498775680843) (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585) := by simp only [q11EdgeS005G020082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P05LogH2 = N3.frac (187733303676432428094034199573000900912262085197792466486001233272165326432) (936856701652505601569110109856070453102715292707754209781323363727037180785) := by simp only [q11EdgeS005G020082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (936856701652505601569110109856070453102715292707754209781323363727037180785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3630063871651629572689 : Int) * (187733303676432428094034199573000900912262085197792466486001233272165326432 : Int) * (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 : Int) = (681483883181621403851126874347252421629960259682499694404625021145106798457192639172646357015648 : Int) * 1345047059664770522227281 * 936856701652505601569110109856070453102715292707754209781323363727037180785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH2) = N3.frac (681483883181621403851126874347252421629960259682499694404625021145106798457192639172646357015648) (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 + (681483883181621403851126874347252421629960259682499694404625021145106798457192639172646357015648 : Int) * 3) * (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 : Int) = (420720267844827560797591619501140235314073575002000852948935564166137627367604822282538498775680843 : Int) * 3 * 1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH2)) = N3.frac (420720267844827560797591619501140235314073575002000852948935564166137627367604822282538498775680843) (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (420720267844827560797591619501140235314073575002000852948935564166137627367604822282538498775680843 : Int) * 1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 = (420720267844827560797591619501140235314073575002000852948935564166137627367604822282538498775680843 : Int) * 1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH2)) = q11EdgeS005G020082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 1 4 q11EdgeS005G020082P05LogH2 q11EdgeS005G020082P05LogH1 q11EdgeS005G020082P05LogH2_exact hBridge32
theorem q11EdgeS005G020082P05LogH0_exact : hsum (q11EdgeS005G020082P05LogY ^ 2) 0 6 = q11EdgeS005G020082P05LogH0 := by
  have hBridge1 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge8 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P05LogH0 = N3.frac (1696443035382708029383248699645434396432706870294960421098363362728285486735352728563772867132776836717333602291234435851212) (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385) := by simp only [q11EdgeS005G020082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P05LogH1 = N3.frac (420720267844827560797591619501140235314073575002000852948935564166137627367604822282538498775680843) (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585) := by simp only [q11EdgeS005G020082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3630063871651629572689 : Int) * (420720267844827560797591619501140235314073575002000852948935564166137627367604822282538498775680843 : Int) * (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 : Int) = (1527241444375105331033719892164893006553912313336546720387575207513626849935778503898335400837563109184511710389133296827 : Int) * 1345047059664770522227281 * 1260116351884937818181221477880378948677330844226955059763592817434977561707442888930097557255995585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH1) = N3.frac (1527241444375105331033719892164893006553912313336546720387575207513626849935778503898335400837563109184511710389133296827) (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 + (1527241444375105331033719892164893006553912313336546720387575207513626849935778503898335400837563109184511710389133296827 : Int) * 1) * (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 : Int) = (1696443035382708029383248699645434396432706870294960421098363362728285486735352728563772867132776836717333602291234435851212 : Int) * 1 * 1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH1)) = N3.frac (1696443035382708029383248699645434396432706870294960421098363362728285486735352728563772867132776836717333602291234435851212) (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1696443035382708029383248699645434396432706870294960421098363362728285486735352728563772867132776836717333602291234435851212 : Int) * 1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 = (1696443035382708029383248699645434396432706870294960421098363362728285486735352728563772867132776836717333602291234435851212 : Int) * 1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P05LogY ^ 2) * q11EdgeS005G020082P05LogH1)) = q11EdgeS005G020082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 0 5 q11EdgeS005G020082P05LogH1 q11EdgeS005G020082P05LogH0 q11EdgeS005G020082P05LogH1_exact hBridge32
theorem q11EdgeS005G020082P05LogP0_exact : (q11EdgeS005G020082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P05LogP0 := by
  have hBridge1 : q11EdgeS005G020082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082P05LogP1_exact : (q11EdgeS005G020082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P05LogP1 := by
  have hBridge1 : q11EdgeS005G020082P05LogP1 = N3.frac (3630063871651629572689) (1345047059664770522227281) := by simp only [q11EdgeS005G020082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge10 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3630063871651629572689 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1 * 1345047059664770522227281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P05LogP0 * (q11EdgeS005G020082P05LogY ^ 2)) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3630063871651629572689 : Int) * 1345047059664770522227281 = (3630063871651629572689 : Int) * 1345047059664770522227281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P05LogP0 * (q11EdgeS005G020082P05LogY ^ 2)) = q11EdgeS005G020082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 0 q11EdgeS005G020082P05LogP0 q11EdgeS005G020082P05LogP1 q11EdgeS005G020082P05LogP0_exact hBridge19
theorem q11EdgeS005G020082P05LogP2_exact : (q11EdgeS005G020082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P05LogP2 := by
  have hBridge1 : q11EdgeS005G020082P05LogP2 = N3.frac (13177363712270418579611635538240848734690721) (1809151592712844753105316724455489902073020652961) := by simp only [q11EdgeS005G020082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P05LogP1 = N3.frac (3630063871651629572689) (1345047059664770522227281) := by simp only [q11EdgeS005G020082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge10 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge9.trans hBridge8
  have hInt11 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1809151592712844753105316724455489902073020652961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3630063871651629572689 : Int) * (3630063871651629572689 : Int) * (1809151592712844753105316724455489902073020652961 : Int) = (13177363712270418579611635538240848734690721 : Int) * 1345047059664770522227281 * 1345047059664770522227281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P05LogP1 * (q11EdgeS005G020082P05LogY ^ 2)) = N3.frac (13177363712270418579611635538240848734690721) (1809151592712844753105316724455489902073020652961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1809151592712844753105316724455489902073020652961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1809151592712844753105316724455489902073020652961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13177363712270418579611635538240848734690721 : Int) * 1809151592712844753105316724455489902073020652961 = (13177363712270418579611635538240848734690721 : Int) * 1809151592712844753105316724455489902073020652961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P05LogP1 * (q11EdgeS005G020082P05LogY ^ 2)) = q11EdgeS005G020082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 1 q11EdgeS005G020082P05LogP1 q11EdgeS005G020082P05LogP2 q11EdgeS005G020082P05LogP1_exact hBridge19
theorem q11EdgeS005G020082P05LogP3_exact : (q11EdgeS005G020082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P05LogP3 := by
  have hBridge1 : q11EdgeS005G020082P05LogP3 = N3.frac (47834671935526045752889642983635240281533141440792191855803318769) (2433394030266248315763922363262520657409650110929231713717723022667629041) := by simp only [q11EdgeS005G020082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P05LogP2 = N3.frac (13177363712270418579611635538240848734690721) (1809151592712844753105316724455489902073020652961) := by simp only [q11EdgeS005G020082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge10 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge9.trans hBridge8
  have hInt11 : (1809151592712844753105316724455489902073020652961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2433394030266248315763922363262520657409650110929231713717723022667629041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13177363712270418579611635538240848734690721 : Int) * (3630063871651629572689 : Int) * (2433394030266248315763922363262520657409650110929231713717723022667629041 : Int) = (47834671935526045752889642983635240281533141440792191855803318769 : Int) * 1809151592712844753105316724455489902073020652961 * 1345047059664770522227281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P05LogP2 * (q11EdgeS005G020082P05LogY ^ 2)) = N3.frac (47834671935526045752889642983635240281533141440792191855803318769) (2433394030266248315763922363262520657409650110929231713717723022667629041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2433394030266248315763922363262520657409650110929231713717723022667629041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2433394030266248315763922363262520657409650110929231713717723022667629041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (47834671935526045752889642983635240281533141440792191855803318769 : Int) * 2433394030266248315763922363262520657409650110929231713717723022667629041 = (47834671935526045752889642983635240281533141440792191855803318769 : Int) * 2433394030266248315763922363262520657409650110929231713717723022667629041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P05LogP2 * (q11EdgeS005G020082P05LogY ^ 2)) = q11EdgeS005G020082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 2 q11EdgeS005G020082P05LogP2 q11EdgeS005G020082P05LogP3 q11EdgeS005G020082P05LogP2_exact hBridge19
theorem q11EdgeS005G020082P05LogP4_exact : (q11EdgeS005G020082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P05LogP4 := by
  have hBridge1 : q11EdgeS005G020082P05LogP4 = N3.frac (173642914405461226900123024597368271332797323877849902289507282917887917313271523499841) (3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521) := by simp only [q11EdgeS005G020082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P05LogP3 = N3.frac (47834671935526045752889642983635240281533141440792191855803318769) (2433394030266248315763922363262520657409650110929231713717723022667629041) := by simp only [q11EdgeS005G020082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge10 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge9.trans hBridge8
  have hInt11 : (2433394030266248315763922363262520657409650110929231713717723022667629041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (47834671935526045752889642983635240281533141440792191855803318769 : Int) * (3630063871651629572689 : Int) * (3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521 : Int) = (173642914405461226900123024597368271332797323877849902289507282917887917313271523499841 : Int) * 2433394030266248315763922363262520657409650110929231713717723022667629041 * 1345047059664770522227281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P05LogP3 * (q11EdgeS005G020082P05LogY ^ 2)) = N3.frac (173642914405461226900123024597368271332797323877849902289507282917887917313271523499841) (3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173642914405461226900123024597368271332797323877849902289507282917887917313271523499841 : Int) * 3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521 = (173642914405461226900123024597368271332797323877849902289507282917887917313271523499841 : Int) * 3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P05LogP3 * (q11EdgeS005G020082P05LogY ^ 2)) = q11EdgeS005G020082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 3 q11EdgeS005G020082P05LogP3 q11EdgeS005G020082P05LogP4 q11EdgeS005G020082P05LogP3_exact hBridge19
theorem q11EdgeS005G020082P05LogP5_exact : (q11EdgeS005G020082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P05LogP5 := by
  have hBridge1 : q11EdgeS005G020082P05LogP5 = N3.frac (630334870151561102975973218819035722046825905697025876131586638372592421802479078903143576151344412589442449) (4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401) := by simp only [q11EdgeS005G020082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P05LogP4 = N3.frac (173642914405461226900123024597368271332797323877849902289507282917887917313271523499841) (3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521) := by simp only [q11EdgeS005G020082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge10 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge9.trans hBridge8
  have hInt11 : (3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (173642914405461226900123024597368271332797323877849902289507282917887917313271523499841 : Int) * (3630063871651629572689 : Int) * (4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401 : Int) = (630334870151561102975973218819035722046825905697025876131586638372592421802479078903143576151344412589442449 : Int) * 3273029485415422904366809033455529736824235959031052103282059266064876783655695815402850798067521 * 1345047059664770522227281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P05LogP4 * (q11EdgeS005G020082P05LogY ^ 2)) = N3.frac (630334870151561102975973218819035722046825905697025876131586638372592421802479078903143576151344412589442449) (4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (630334870151561102975973218819035722046825905697025876131586638372592421802479078903143576151344412589442449 : Int) * 4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401 = (630334870151561102975973218819035722046825905697025876131586638372592421802479078903143576151344412589442449 : Int) * 4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P05LogP4 * (q11EdgeS005G020082P05LogY ^ 2)) = q11EdgeS005G020082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 4 q11EdgeS005G020082P05LogP4 q11EdgeS005G020082P05LogP5 q11EdgeS005G020082P05LogP4_exact hBridge19
theorem q11EdgeS005G020082P05LogP6_exact : (q11EdgeS005G020082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P05LogP6 := by
  have hBridge1 : q11EdgeS005G020082P05LogP6 = N3.frac (2288155839179403096249829024897065816473537031274026446475522280224491632491886372747968893459250343564968480917186174034627675361) (5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681) := by simp only [q11EdgeS005G020082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P05LogP5 = N3.frac (630334870151561102975973218819035722046825905697025876131586638372592421802479078903143576151344412589442449) (4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401) := by simp only [q11EdgeS005G020082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge10 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge9.trans hBridge8
  have hInt11 : (4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (630334870151561102975973218819035722046825905697025876131586638372592421802479078903143576151344412589442449 : Int) * (3630063871651629572689 : Int) * (5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681 : Int) = (2288155839179403096249829024897065816473537031274026446475522280224491632491886372747968893459250343564968480917186174034627675361 : Int) * 4402378685554111491044714233125375333574423267484737336046690357196810025676407662493180601901140970410776858651546240401 * 1345047059664770522227281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P05LogP5 * (q11EdgeS005G020082P05LogY ^ 2)) = N3.frac (2288155839179403096249829024897065816473537031274026446475522280224491632491886372747968893459250343564968480917186174034627675361) (5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2288155839179403096249829024897065816473537031274026446475522280224491632491886372747968893459250343564968480917186174034627675361 : Int) * 5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681 = (2288155839179403096249829024897065816473537031274026446475522280224491632491886372747968893459250343564968480917186174034627675361 : Int) * 5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P05LogP5 * (q11EdgeS005G020082P05LogY ^ 2)) = q11EdgeS005G020082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05LogY ^ 2) 5 q11EdgeS005G020082P05LogP5 q11EdgeS005G020082P05LogP6 q11EdgeS005G020082P05LogP5_exact hBridge19
def q11EdgeS005G020082P05LogPositive : QI := ⟨((114342944111 : Rat) / 1099511627776), ((114342944113 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082P05LogPositive_exact : logPos q11EdgeS005G020082P05LogArgument q11EdgeS005G020082P05LogK = q11EdgeS005G020082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082P05LogArgument q11EdgeS005G020082P05LogK q11EdgeS005G020082P05LogDown q11EdgeS005G020082P05LogUp q11EdgeS005G020082P05LogY q11EdgeS005G020082P05LogH0 q11EdgeS005G020082P05LogP6 q11EdgeS005G020082P05LogPositive
    q11EdgeS005G020082P05LogDown_exact q11EdgeS005G020082P05LogUp_exact q11EdgeS005G020082P05LogY_exact q11EdgeS005G020082P05LogH0_exact q11EdgeS005G020082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P05LogDown = N3.frac (610005825271) (549755813888) := by simp only [q11EdgeS005G020082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P05LogUp = N3.frac (1220011650543) (1099511627776) := by simp only [q11EdgeS005G020082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P05LogY = N3.frac (60250011383) (1159761639159) := by simp only [q11EdgeS005G020082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082P05LogH0 = N3.frac (1696443035382708029383248699645434396432706870294960421098363362728285486735352728563772867132776836717333602291234435851212) (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385) := by simp only [q11EdgeS005G020082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P05LogP6 = N3.frac (2288155839179403096249829024897065816473537031274026446475522280224491632491886372747968893459250343564968480917186174034627675361) (5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681) := by simp only [q11EdgeS005G020082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (610005825271 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1159761639159 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1159761639159 ≤ (60250011383 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G020082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60250011383 : Int) * (1696443035382708029383248699645434396432706870294960421098363362728285486735352728563772867132776836717333602291234435851212 : Int) * (1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215 : Int) = (102210712192419230531706232623157370449050323528773669938710865967049358511878697404487424486176350984618081891455269641157106294346196 : Int) * 1159761639159 * 1694915793938332924052214979753269503426152957981623874377975787520771859885416950059874531731939273608149090580845302554385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogH0) = N3.frac (102210712192419230531706232623157370449050323528773669938710865967049358511878697404487424486176350984618081891455269641157106294346196) (1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (102210712192419230531706232623157370449050323528773669938710865967049358511878697404487424486176350984618081891455269641157106294346196 : Int) * (1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215 : Int) = (204421424384838461063412465246314740898100647057547339877421731934098717023757394808974848972352701969236163782910539282314212588692392 : Int) * 1 * 1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogH0)) = N3.frac (204421424384838461063412465246314740898100647057547339877421731934098717023757394808974848972352701969236163782910539282314212588692392) (1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6867420116146280774580533640006851687547006673953931650536917268805037236068945027661437582287783940639264085531646139340276066117520068910667626562123328279 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60250011383 : Int) * (2288155839179403096249829024897065816473537031274026446475522280224491632491886372747968893459250343564968480917186174034627675361 : Int) * (6867420116146280774580533640006851687547006673953931650536917268805037236068945027661437582287783940639264085531646139340276066117520068910667626562123328279 : Int) = (137861415356636953928197643361852005845830795052532120392393257614395736653024406613207706821049747446436011775296685265916536476667078634263 : Int) * 1159761639159 * 5921406506535415024225855301940143490587141121116678193801998512205075160817884300699304280469130571100629691310772884101112416208692340386579681 := by decide +kernel
  have hBridge31 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) = N3.frac (137861415356636953928197643361852005845830795052532120392393257614395736653024406613207706821049747446436011775296685265916536476667078634263) (6867420116146280774580533640006851687547006673953931650536917268805037236068945027661437582287783940639264085531646139340276066117520068910667626562123328279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1159761639159 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (60250011383 : Int) * (60250011383 : Int) * (1345047059664770522227281 : Int) = (3630063871651629572689 : Int) * 1159761639159 * 1159761639159 := by decide +kernel
  have hBridge36 : (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) = N3.frac (3630063871651629572689) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G020082P05LogY ^ 2) = (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogY) := pow_two q11EdgeS005G020082P05LogY
  have hBridge38 : (q11EdgeS005G020082P05LogY ^ 2) = N3.frac (3630063871651629572689) (1345047059664770522227281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1345047059664770522227281 - (3630063871651629572689 : Int) * 1) * (1345047059664770522227281 : Int) = (1341416995793118892654592 : Int) * 1 * 1345047059664770522227281 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2)) = N3.frac (1341416995793118892654592) (1345047059664770522227281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6867420116146280774580533640006851687547006673953931650536917268805037236068945027661437582287783940639264085531646139340276066117520068910667626562123328279 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1345047059664770522227281 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6848886063024533932075556929102347474393471906586997983283604091027639719270839655667918165442327489246265299736497105102904737645760033709481312808314339328 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1341416995793118892654592 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (137861415356636953928197643361852005845830795052532120392393257614395736653024406613207706821049747446436011775296685265916536476667078634263 : Int) * 1345047059664770522227281 * (6848886063024533932075556929102347474393471906586997983283604091027639719270839655667918165442327489246265299736497105102904737645760033709481312808314339328 : Int) = (137861415356636953928197643361852005845830795052532120392393257614395736653024406613207706821049747446436011775296685265916536476667078634263 : Int) * 6867420116146280774580533640006851687547006673953931650536917268805037236068945027661437582287783940639264085531646139340276066117520068910667626562123328279 * (1341416995793118892654592 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) / ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2))) = N3.frac (137861415356636953928197643361852005845830795052532120392393257614395736653024406613207706821049747446436011775296685265916536476667078634263) (6848886063024533932075556929102347474393471906586997983283604091027639719270839655667918165442327489246265299736497105102904737645760033709481312808314339328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6848886063024533932075556929102347474393471906586997983283604091027639719270839655667918165442327489246265299736497105102904737645760033709481312808314339328 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3424443031512266966037778464551173737196735953293498991641802045513819859635419827833959082721163744623132649868248552551452368822880016854740656404157169664 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (137861415356636953928197643361852005845830795052532120392393257614395736653024406613207706821049747446436011775296685265916536476667078634263 : Int) * (3424443031512266966037778464551173737196735953293498991641802045513819859635419827833959082721163744623132649868248552551452368822880016854740656404157169664 : Int) = (137861415356636953928197643361852005845830795052532120392393257614395736653024406613207706821049747446436011775296685265916536476667078634263 : Int) * 1 * 6848886063024533932075556929102347474393471906586997983283604091027639719270839655667918165442327489246265299736497105102904737645760033709481312808314339328 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) / ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2)))) = N3.frac (137861415356636953928197643361852005845830795052532120392393257614395736653024406613207706821049747446436011775296685265916536476667078634263) (3424443031512266966037778464551173737196735953293498991641802045513819859635419827833959082721163744623132649868248552551452368822880016854740656404157169664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G020082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G020082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G020082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G020082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1220011650543 : Int) * 549755813888 - (610005825271 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G020082P05LogUp - q11EdgeS005G020082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1220011650542 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (610005825271 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1220011650542 : Int) = (1 : Int) * 1099511627776 * (610005825271 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G020082P05LogUp - q11EdgeS005G020082P05LogDown) / q11EdgeS005G020082P05LogDown) = N3.frac (1) (1220011650542) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3424443031512266966037778464551173737196735953293498991641802045513819859635419827833959082721163744623132649868248552551452368822880016854740656404157169664 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((204421424384838461063412465246314740898100647057547339877421731934098717023757394808974848972352701969236163782910539282314212588692392 : Int) * 3424443031512266966037778464551173737196735953293498991641802045513819859635419827833959082721163744623132649868248552551452368822880016854740656404157169664 - (137861415356636953928197643361852005845830795052532120392393257614395736653024406613207706821049747446436011775296685265916536476667078634263 : Int) * 1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215) * (439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880 : Int) = (45702395495676686598299153305719657321185888232055095401939507124803950838981710480612661355332531973564213836041876399243515848626960652392289947512740980259 : Int) * 1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215 * 3424443031512266966037778464551173737196735953293498991641802045513819859635419827833959082721163744623132649868248552551452368822880016854740656404157169664 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) / ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2))))) = N3.frac (45702395495676686598299153305719657321185888232055095401939507124803950838981710480612661355332531973564213836041876399243515848626960652392289947512740980259) (439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G020082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((45702395495676686598299153305719657321185888232055095401939507124803950838981710480612661355332531973564213836041876399243515848626960652392289947512740980259 : Int) * 1 + (0 : Int) * 439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880) * (439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880 : Int) = (45702395495676686598299153305719657321185888232055095401939507124803950838981710480612661355332531973564213836041876399243515848626960652392289947512740980259 : Int) * 439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) / ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2))))) + ((q11EdgeS005G020082P05LogK : Rat) * L2.lo)) = N3.frac (45702395495676686598299153305719657321185888232055095401939507124803950838981710480612661355332531973564213836041876399243515848626960652392289947512740980259) (439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3424443031512266966037778464551173737196735953293498991641802045513819859635419827833959082721163744623132649868248552551452368822880016854740656404157169664 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((204421424384838461063412465246314740898100647057547339877421731934098717023757394808974848972352701969236163782910539282314212588692392 : Int) * 3424443031512266966037778464551173737196735953293498991641802045513819859635419827833959082721163744623132649868248552551452368822880016854740656404157169664 + (137861415356636953928197643361852005845830795052532120392393257614395736653024406613207706821049747446436011775296685265916536476667078634263 : Int) * 1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215) * (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 : Int) = (137107186487030165948187284527613496675743053322209787495530711824144554659753494526555206894790688090626893716431162953459614524328536712909956876188771323287 : Int) * 1965698319414398868162654301423305836683001121058224556749209500863504268981592239921602530115311451153634777552096315498278837343162215 * 3424443031512266966037778464551173737196735953293498991641802045513819859635419827833959082721163744623132649868248552551452368822880016854740656404157169664 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) / ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2))))) = N3.frac (137107186487030165948187284527613496675743053322209787495530711824144554659753494526555206894790688090626893716431162953459614524328536712909956876188771323287) (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1220011650542 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((137107186487030165948187284527613496675743053322209787495530711824144554659753494526555206894790688090626893716431162953459614524328536712909956876188771323287 : Int) * 1220011650542 + (1 : Int) * 1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640) * (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 : Int) = (137107186488110820027635221168926522702388406899266991583092492481176484372401332554744944609538933654883676793750735797122269066575859023396713387247705165207 : Int) * 1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 * 1220011650542 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) / ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2))))) + ((q11EdgeS005G020082P05LogUp - q11EdgeS005G020082P05LogDown) / q11EdgeS005G020082P05LogDown)) = N3.frac (137107186488110820027635221168926522702388406899266991583092492481176484372401332554744944609538933654883676793750735797122269066575859023396713387247705165207) (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G020082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((137107186488110820027635221168926522702388406899266991583092492481176484372401332554744944609538933654883676793750735797122269066575859023396713387247705165207 : Int) * 1 + (0 : Int) * 1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640) * (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 : Int) = (137107186488110820027635221168926522702388406899266991583092492481176484372401332554744944609538933654883676793750735797122269066575859023396713387247705165207 : Int) * 1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) / ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2))))) + ((q11EdgeS005G020082P05LogUp - q11EdgeS005G020082P05LogDown) / q11EdgeS005G020082P05LogDown)) + ((q11EdgeS005G020082P05LogK : Rat) * L2.hi)) = N3.frac (137107186488110820027635221168926522702388406899266991583092492481176484372401332554744944609538933654883676793750735797122269066575859023396713387247705165207) (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880 : Nat) := by decide +kernel
  have hInt113 : (114342944111 : Int) * 439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880 ≤ (45702395495676686598299153305719657321185888232055095401939507124803950838981710480612661355332531973564213836041876399243515848626960652392289947512740980259 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (45702395495676686598299153305719657321185888232055095401939507124803950838981710480612661355332531973564213836041876399243515848626960652392289947512740980259 : Int) * 1099511627776 < ((114342944111 : Int)+1) * 439470189044074260641514902950733962940247780672665703927364595840940215319878877905358082282549347226635356733091897577436387332269602163025050905200170106880 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) / ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2))))) + ((q11EdgeS005G020082P05LogK : Rat) * L2.lo))) = N3.frac (114342944111) 1099511627776 := root129_rdn_cert (114342944111 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 : Nat) := by decide +kernel
  have hInt117 : ((114342944113 : Int)-1) * 1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 < (137107186488110820027635221168926522702388406899266991583092492481176484372401332554744944609538933654883676793750735797122269066575859023396713387247705165207 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (137107186488110820027635221168926522702388406899266991583092492481176484372401332554744944609538933654883676793750735797122269066575859023396713387247705165207 : Int) * 1099511627776 ≤ (114342944113 : Int) * 1318410567132222781924544708852201888820743342017997111782093787522820645959636633716074246847648041679906070199275692732309161996808806489075152715600510320640 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) / ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2))))) + ((q11EdgeS005G020082P05LogUp - q11EdgeS005G020082P05LogDown) / q11EdgeS005G020082P05LogDown)) + ((q11EdgeS005G020082P05LogK : Rat) * L2.hi))) = N3.frac (114342944113) 1099511627776 := root129_rup_cert (114342944113 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G020082P05LogPositive.lo = N3.frac (114342944111) (1099511627776) := by simp only [q11EdgeS005G020082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G020082P05LogPositive.hi = N3.frac (114342944113) (1099511627776) := by simp only [q11EdgeS005G020082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (114342944111 : Int) * 1099511627776 = (114342944111 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) / ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2))))) + ((q11EdgeS005G020082P05LogK : Rat) * L2.lo))) = q11EdgeS005G020082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (114342944113 : Int) * 1099511627776 = (114342944113 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082P05LogY * q11EdgeS005G020082P05LogP6) / ((1 : Rat) - (q11EdgeS005G020082P05LogY ^ 2))))) + ((q11EdgeS005G020082P05LogUp - q11EdgeS005G020082P05LogDown) / q11EdgeS005G020082P05LogDown)) + ((q11EdgeS005G020082P05LogK : Rat) * L2.hi))) = q11EdgeS005G020082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G020082P05LogValue : QI := ⟨((114342944111 : Rat) / 1099511627776), ((114342944113 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082P05LogValue_exact : logI q11EdgeS005G020082P05LogArgument = q11EdgeS005G020082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082P05LogArgument q11EdgeS005G020082P05LogK q11EdgeS005G020082P05LogPositive q11EdgeS005G020082P05LogValue q11EdgeS005G020082P05LogK_exact q11EdgeS005G020082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P05LogArgument = N3.frac (154162805405175426007573895166553099354191769) (138936211829000457185736920023668382506250000) := by simp only [q11EdgeS005G020082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (138936211829000457185736920023668382506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 138936211829000457185736920023668382506250000 < (154162805405175426007573895166553099354191769 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P05LogPositive.lo = N3.frac (114342944111) (1099511627776) := by simp only [q11EdgeS005G020082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082P05LogPositive.hi = N3.frac (114342944113) (1099511627776) := by simp only [q11EdgeS005G020082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082P05LogValue.lo = N3.frac (114342944111) (1099511627776) := by simp only [q11EdgeS005G020082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082P05LogValue.hi = N3.frac (114342944113) (1099511627776) := by simp only [q11EdgeS005G020082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (114342944111 : Int) * 1099511627776 = (114342944111 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P05LogPositive.lo = q11EdgeS005G020082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (114342944113 : Int) * 1099511627776 = (114342944113 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082P05LogPositive.hi = q11EdgeS005G020082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082P05AtanMagnitude : Rat := ((437896617691533021799 : Rat) / 848794734525000000000)
def q11EdgeS005G020082P05AtanReduced : Rat := ((437896617691533021799 : Rat) / 848794734525000000000)
def q11EdgeS005G020082P05AtanRatio : Rat := ((26998500858066043598 : Rat) / 2135486086741533021799)
def q11EdgeS005G020082P05AtanDown : Rat := ((13900893951 : Rat) / 1099511627776)
def q11EdgeS005G020082P05AtanUp : Rat := ((54300367 : Rat) / 4294967296)
def q11EdgeS005G020082P05AtanIndex : Nat := 2
theorem q11EdgeS005G020082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082P05AtanArgument = q11EdgeS005G020082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082P05AtanArgument = N3.frac (-437896617691533021799) (848794734525000000000) := by simp only [q11EdgeS005G020082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (848794734525000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-437896617691533021799 : Int) * 1 < (0 : Int) * 848794734525000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G020082P05AtanArgument) = N3.frac (437896617691533021799) (848794734525000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-437896617691533021799) (848794734525000000000))
  have hBridge8 : q11EdgeS005G020082P05AtanMagnitude = N3.frac (437896617691533021799) (848794734525000000000) := by simp only [q11EdgeS005G020082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (848794734525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (848794734525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (437896617691533021799 : Int) * 848794734525000000000 = (437896617691533021799 : Int) * 848794734525000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G020082P05AtanArgument) = q11EdgeS005G020082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G020082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082P05AtanMagnitude = q11EdgeS005G020082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G020082P05AtanMagnitude = N3.frac (437896617691533021799) (848794734525000000000) := by simp only [q11EdgeS005G020082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (848794734525000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (437896617691533021799 : Int) * 1 ≤ (1 : Int) * 848794734525000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082P05AtanReduced = N3.frac (437896617691533021799) (848794734525000000000) := by simp only [q11EdgeS005G020082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (848794734525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (848794734525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (437896617691533021799 : Int) * 848794734525000000000 = (437896617691533021799 : Int) * 848794734525000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P05AtanMagnitude = q11EdgeS005G020082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082P05AtanIndex_exact : atIdx q11EdgeS005G020082P05AtanReduced = q11EdgeS005G020082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G020082P05AtanReduced = N3.frac (437896617691533021799) (848794734525000000000) := by simp only [q11EdgeS005G020082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (848794734525000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 848794734525000000000 ≤ (437896617691533021799 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (848794734525000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 848794734525000000000 ≤ (437896617691533021799 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (848794734525000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (437896617691533021799 : Int) * 8 < (5 : Int) * 848794734525000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G020082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G020082P05AtanIndex]
theorem q11EdgeS005G020082P05AtanRatio_exact : (q11EdgeS005G020082P05AtanReduced - (q11EdgeS005G020082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082P05AtanReduced * ((q11EdgeS005G020082P05AtanIndex : Rat) / 4)) = q11EdgeS005G020082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G020082P05AtanReduced = N3.frac (437896617691533021799) (848794734525000000000) := by simp only [q11EdgeS005G020082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G020082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G020082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G020082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (848794734525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (848794734525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((437896617691533021799 : Int) * 2 - (1 : Int) * 848794734525000000000) * (848794734525000000000 : Int) = (13499250429033021799 : Int) * 848794734525000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082P05AtanReduced - ((q11EdgeS005G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (13499250429033021799) (848794734525000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (848794734525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1697589469050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (437896617691533021799 : Int) * (1 : Int) * (1697589469050000000000 : Int) = (437896617691533021799 : Int) * 848794734525000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P05AtanReduced * ((q11EdgeS005G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (437896617691533021799) (1697589469050000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1697589469050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1697589469050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1697589469050000000000 + (437896617691533021799 : Int) * 1) * (1697589469050000000000 : Int) = (2135486086741533021799 : Int) * 1 * 1697589469050000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082P05AtanReduced * ((q11EdgeS005G020082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2135486086741533021799) (1697589469050000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (848794734525000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1697589469050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2135486086741533021799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2135486086741533021799 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (13499250429033021799 : Int) * 1697589469050000000000 * (2135486086741533021799 : Int) = (26998500858066043598 : Int) * 848794734525000000000 * (2135486086741533021799 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082P05AtanReduced - ((q11EdgeS005G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P05AtanReduced * ((q11EdgeS005G020082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26998500858066043598) (2135486086741533021799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082P05AtanRatio = N3.frac (26998500858066043598) (2135486086741533021799) := by simp only [q11EdgeS005G020082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2135486086741533021799 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2135486086741533021799 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (26998500858066043598 : Int) * 2135486086741533021799 = (26998500858066043598 : Int) * 2135486086741533021799 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082P05AtanReduced - ((q11EdgeS005G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P05AtanReduced * ((q11EdgeS005G020082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082P05AtanDown_exact : rdn q11EdgeS005G020082P05AtanRatio = q11EdgeS005G020082P05AtanDown := by
  have hBridge1 : q11EdgeS005G020082P05AtanRatio = N3.frac (26998500858066043598) (2135486086741533021799) := by simp only [q11EdgeS005G020082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2135486086741533021799 : Nat) := by decide +kernel
  have hInt3 : (13900893951 : Int) * 2135486086741533021799 ≤ (26998500858066043598 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (26998500858066043598 : Int) * 1099511627776 < ((13900893951 : Int)+1) * 2135486086741533021799 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082P05AtanRatio) = N3.frac (13900893951) 1099511627776 := root129_rdn_cert (13900893951 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13900893951 : Int) * 1099511627776 = (13900893951 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082P05AtanRatio) = q11EdgeS005G020082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082P05AtanUp_exact : rup q11EdgeS005G020082P05AtanRatio = q11EdgeS005G020082P05AtanUp := by
  have hBridge1 : q11EdgeS005G020082P05AtanRatio = N3.frac (26998500858066043598) (2135486086741533021799) := by simp only [q11EdgeS005G020082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2135486086741533021799 : Nat) := by decide +kernel
  have hInt3 : ((13900893952 : Int)-1) * 2135486086741533021799 < (26998500858066043598 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (26998500858066043598 : Int) * 1099511627776 ≤ (13900893952 : Int) * 2135486086741533021799 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082P05AtanRatio) = N3.frac (13900893952) 1099511627776 := root129_rup_cert (13900893952 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P05AtanUp = N3.frac (54300367) (4294967296) := by simp only [q11EdgeS005G020082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13900893952 : Int) * 4294967296 = (54300367 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082P05AtanRatio) = q11EdgeS005G020082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082P05AtanH0 : Rat := ((142016176989504009844916631778115964456281419701772895531071177423408879285957622360693954977187807554403995663326635060731 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G020082P05AtanH1 : Rat := ((117468021519568795210341620549133663109013683778440571206586652620767293416623291135466962626476047 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G020082P05AtanH2 : Rat := ((19433099028681220066360960645420156520852885638481943211076299898181730811 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G020082P05AtanH3 : Rat := ((16074519637751182005727035611790074248682757905415 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G020082P05AtanH4 : Rat := ((13296444902087188386254327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G020082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P05AtanP1 : Rat := ((193234852636948390401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082P05AtanP2 : Rat := ((37339708273623160307254163338424708940801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082P05AtanP3 : Rat := ((7215333025760213968671707221224656487734320991222110545651201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082P05AtanP4 : Rat := ((1394253813959281890689755338211477909705954705935815585100139230791872307322521601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082P05AtanP5 : Rat := ((269418430278925092785534955924172568917597745850786711236947826788165009562243300618244191733503552001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082P05AtanP6 : Rat := ((52061030672626044534024494271030077248873997794831511252682822283066998967075321420017568841019388411809856243453152742401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082P05AtanH6_exact : hsum (-q11EdgeS005G020082P05AtanDown ^ 2) 6 0 = q11EdgeS005G020082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge8 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (-193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082P05AtanH5_exact : hsum (-q11EdgeS005G020082P05AtanDown ^ 2) 5 1 = q11EdgeS005G020082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge8 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (-193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-193234852636948390401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH6)) = q11EdgeS005G020082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P05AtanDown ^ 2) 5 0 q11EdgeS005G020082P05AtanH6 q11EdgeS005G020082P05AtanH5 q11EdgeS005G020082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aab606da2d23e2c9 : q11EdgeS005G020082P05AtanH4 = N3.frac (13296444902087188386254327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanH4_exact : hsum (-q11EdgeS005G020082P05AtanDown ^ 2) 4 2 = q11EdgeS005G020082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge8 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (-193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P05AtanH4 = N3.frac (13296444902087188386254327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aab606da2d23e2c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-193234852636948390401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-193234852636948390401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH5) = N3.frac (-193234852636948390401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-193234852636948390401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296444902087188386254327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH5)) = N3.frac (13296444902087188386254327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296444902087188386254327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296444902087188386254327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH5)) = q11EdgeS005G020082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P05AtanDown ^ 2) 4 1 q11EdgeS005G020082P05AtanH5 q11EdgeS005G020082P05AtanH4 q11EdgeS005G020082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9cc88710386f310e : q11EdgeS005G020082P05AtanH3 = N3.frac (16074519637751182005727035611790074248682757905415) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanH3_exact : hsum (-q11EdgeS005G020082P05AtanDown ^ 2) 3 3 = q11EdgeS005G020082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge8 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (-193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P05AtanH3 = N3.frac (16074519637751182005727035611790074248682757905415) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9cc88710386f310e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P05AtanH4 = N3.frac (13296444902087188386254327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aab606da2d23e2c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-193234852636948390401 : Int) * (13296444902087188386254327 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-285481841250013501928221155576995361785723903 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH4) = N3.frac (-285481841250013501928221155576995361785723903) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-285481841250013501928221155576995361785723903 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074519637751182005727035611790074248682757905415 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH4)) = N3.frac (16074519637751182005727035611790074248682757905415) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074519637751182005727035611790074248682757905415 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074519637751182005727035611790074248682757905415 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH4)) = q11EdgeS005G020082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P05AtanDown ^ 2) 3 2 q11EdgeS005G020082P05AtanH4 q11EdgeS005G020082P05AtanH3 q11EdgeS005G020082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9cbdbcd795328f61 : q11EdgeS005G020082P05AtanH2 = N3.frac (19433099028681220066360960645420156520852885638481943211076299898181730811) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanH2_exact : hsum (-q11EdgeS005G020082P05AtanDown ^ 2) 2 4 = q11EdgeS005G020082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge8 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (-193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P05AtanH2 = N3.frac (19433099028681220066360960645420156520852885638481943211076299898181730811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cbdbcd795328f61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P05AtanH3 = N3.frac (16074519637751182005727035611790074248682757905415) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9cc88710386f310e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-193234852636948390401 : Int) * (16074519637751182005727035611790074248682757905415 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-443736776201511811062372550389430649887445429973065652273663207417345 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH3) = N3.frac (-443736776201511811062372550389430649887445429973065652273663207417345) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-443736776201511811062372550389430649887445429973065652273663207417345 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19433099028681220066360960645420156520852885638481943211076299898181730811 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH3)) = N3.frac (19433099028681220066360960645420156520852885638481943211076299898181730811) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19433099028681220066360960645420156520852885638481943211076299898181730811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19433099028681220066360960645420156520852885638481943211076299898181730811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH3)) = q11EdgeS005G020082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P05AtanDown ^ 2) 2 3 q11EdgeS005G020082P05AtanH3 q11EdgeS005G020082P05AtanH2 q11EdgeS005G020082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cdfb367935b35d9f : q11EdgeS005G020082P05AtanH1 = N3.frac (117468021519568795210341620549133663109013683778440571206586652620767293416623291135466962626476047) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanH1_exact : hsum (-q11EdgeS005G020082P05AtanDown ^ 2) 1 5 = q11EdgeS005G020082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge8 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (-193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P05AtanH1 = N3.frac (117468021519568795210341620549133663109013683778440571206586652620767293416623291135466962626476047) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cdfb367935b35d9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P05AtanH2 = N3.frac (19433099028681220066360960645420156520852885638481943211076299898181730811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cbdbcd795328f61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-193234852636948390401 : Int) * (19433099028681220066360960645420156520852885638481943211076299898181730811 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-3755152027086440461524430063901064711688317058443713500211936484930500437313038598650718345211 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH2) = N3.frac (-3755152027086440461524430063901064711688317058443713500211936484930500437313038598650718345211) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-3755152027086440461524430063901064711688317058443713500211936484930500437313038598650718345211 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117468021519568795210341620549133663109013683778440571206586652620767293416623291135466962626476047 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH2)) = N3.frac (117468021519568795210341620549133663109013683778440571206586652620767293416623291135466962626476047) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117468021519568795210341620549133663109013683778440571206586652620767293416623291135466962626476047 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117468021519568795210341620549133663109013683778440571206586652620767293416623291135466962626476047 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH2)) = q11EdgeS005G020082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P05AtanDown ^ 2) 1 4 q11EdgeS005G020082P05AtanH2 q11EdgeS005G020082P05AtanH1 q11EdgeS005G020082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1f2ca633a42332df : q11EdgeS005G020082P05AtanH0 = N3.frac (142016176989504009844916631778115964456281419701772895531071177423408879285957622360693954977187807554403995663326635060731) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanH0_exact : hsum (-q11EdgeS005G020082P05AtanDown ^ 2) 0 6 = q11EdgeS005G020082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge8 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (-193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P05AtanH0 = N3.frac (142016176989504009844916631778115964456281419701772895531071177423408879285957622360693954977187807554403995663326635060731) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f2ca633a42332df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P05AtanH1 = N3.frac (117468021519568795210341620549133663109013683778440571206586652620767293416623291135466962626476047) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cdfb367935b35d9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-193234852636948390401 : Int) * (117468021519568795210341620549133663109013683778440571206586652620767293416623291135466962626476047 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-7566305275962586158922682049688631852398903834397674615087186326739924968643343936539453219773174570678795174477074949 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH1) = N3.frac (-7566305275962586158922682049688631852398903834397674615087186326739924968643343936539453219773174570678795174477074949) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-7566305275962586158922682049688631852398903834397674615087186326739924968643343936539453219773174570678795174477074949 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142016176989504009844916631778115964456281419701772895531071177423408879285957622360693954977187807554403995663326635060731 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH1)) = N3.frac (142016176989504009844916631778115964456281419701772895531071177423408879285957622360693954977187807554403995663326635060731) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142016176989504009844916631778115964456281419701772895531071177423408879285957622360693954977187807554403995663326635060731 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142016176989504009844916631778115964456281419701772895531071177423408879285957622360693954977187807554403995663326635060731 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P05AtanDown ^ 2)) * q11EdgeS005G020082P05AtanH1)) = q11EdgeS005G020082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P05AtanDown ^ 2) 0 5 q11EdgeS005G020082P05AtanH1 q11EdgeS005G020082P05AtanH0 q11EdgeS005G020082P05AtanH1_exact hBridge33
theorem q11EdgeS005G020082P05AtanP0_exact : (q11EdgeS005G020082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G020082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_abb965ba9b4c8524 : q11EdgeS005G020082P05AtanP1 = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanP1_exact : (q11EdgeS005G020082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G020082P05AtanP1 = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_abb965ba9b4c8524
  have hBridge2 : q11EdgeS005G020082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge10 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (193234852636948390401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P05AtanP0 * (q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193234852636948390401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (193234852636948390401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P05AtanP0 * (q11EdgeS005G020082P05AtanDown ^ 2)) = q11EdgeS005G020082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05AtanDown ^ 2) 0 q11EdgeS005G020082P05AtanP0 q11EdgeS005G020082P05AtanP1 q11EdgeS005G020082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c53110a0e4a8e58c : q11EdgeS005G020082P05AtanP2 = N3.frac (37339708273623160307254163338424708940801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanP2_exact : (q11EdgeS005G020082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G020082P05AtanP2 = N3.frac (37339708273623160307254163338424708940801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c53110a0e4a8e58c
  have hBridge2 : q11EdgeS005G020082P05AtanP1 = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_abb965ba9b4c8524
  have hBridge3 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge10 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193234852636948390401 : Int) * (193234852636948390401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (37339708273623160307254163338424708940801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P05AtanP1 * (q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (37339708273623160307254163338424708940801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37339708273623160307254163338424708940801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (37339708273623160307254163338424708940801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P05AtanP1 * (q11EdgeS005G020082P05AtanDown ^ 2)) = q11EdgeS005G020082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05AtanDown ^ 2) 1 q11EdgeS005G020082P05AtanP1 q11EdgeS005G020082P05AtanP2 q11EdgeS005G020082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e4bb115d268e3e5c : q11EdgeS005G020082P05AtanP3 = N3.frac (7215333025760213968671707221224656487734320991222110545651201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanP3_exact : (q11EdgeS005G020082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G020082P05AtanP3 = N3.frac (7215333025760213968671707221224656487734320991222110545651201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4bb115d268e3e5c
  have hBridge2 : q11EdgeS005G020082P05AtanP2 = N3.frac (37339708273623160307254163338424708940801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c53110a0e4a8e58c
  have hBridge3 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge10 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37339708273623160307254163338424708940801 : Int) * (193234852636948390401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7215333025760213968671707221224656487734320991222110545651201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P05AtanP2 * (q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (7215333025760213968671707221224656487734320991222110545651201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7215333025760213968671707221224656487734320991222110545651201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7215333025760213968671707221224656487734320991222110545651201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P05AtanP2 * (q11EdgeS005G020082P05AtanDown ^ 2)) = q11EdgeS005G020082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05AtanDown ^ 2) 2 q11EdgeS005G020082P05AtanP2 q11EdgeS005G020082P05AtanP3 q11EdgeS005G020082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7653535aef5f0fff : q11EdgeS005G020082P05AtanP4 = N3.frac (1394253813959281890689755338211477909705954705935815585100139230791872307322521601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanP4_exact : (q11EdgeS005G020082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G020082P05AtanP4 = N3.frac (1394253813959281890689755338211477909705954705935815585100139230791872307322521601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7653535aef5f0fff
  have hBridge2 : q11EdgeS005G020082P05AtanP3 = N3.frac (7215333025760213968671707221224656487734320991222110545651201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4bb115d268e3e5c
  have hBridge3 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge10 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7215333025760213968671707221224656487734320991222110545651201 : Int) * (193234852636948390401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1394253813959281890689755338211477909705954705935815585100139230791872307322521601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P05AtanP3 * (q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (1394253813959281890689755338211477909705954705935815585100139230791872307322521601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1394253813959281890689755338211477909705954705935815585100139230791872307322521601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1394253813959281890689755338211477909705954705935815585100139230791872307322521601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P05AtanP3 * (q11EdgeS005G020082P05AtanDown ^ 2)) = q11EdgeS005G020082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05AtanDown ^ 2) 3 q11EdgeS005G020082P05AtanP3 q11EdgeS005G020082P05AtanP4 q11EdgeS005G020082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6875b94dd5e4797b : q11EdgeS005G020082P05AtanP5 = N3.frac (269418430278925092785534955924172568917597745850786711236947826788165009562243300618244191733503552001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanP5_exact : (q11EdgeS005G020082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G020082P05AtanP5 = N3.frac (269418430278925092785534955924172568917597745850786711236947826788165009562243300618244191733503552001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6875b94dd5e4797b
  have hBridge2 : q11EdgeS005G020082P05AtanP4 = N3.frac (1394253813959281890689755338211477909705954705935815585100139230791872307322521601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7653535aef5f0fff
  have hBridge3 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge10 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1394253813959281890689755338211477909705954705935815585100139230791872307322521601 : Int) * (193234852636948390401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (269418430278925092785534955924172568917597745850786711236947826788165009562243300618244191733503552001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P05AtanP4 * (q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (269418430278925092785534955924172568917597745850786711236947826788165009562243300618244191733503552001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269418430278925092785534955924172568917597745850786711236947826788165009562243300618244191733503552001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (269418430278925092785534955924172568917597745850786711236947826788165009562243300618244191733503552001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P05AtanP4 * (q11EdgeS005G020082P05AtanDown ^ 2)) = q11EdgeS005G020082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05AtanDown ^ 2) 4 q11EdgeS005G020082P05AtanP4 q11EdgeS005G020082P05AtanP5 q11EdgeS005G020082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5027acb5d43caec3 : q11EdgeS005G020082P05AtanP6 = N3.frac (52061030672626044534024494271030077248873997794831511252682822283066998967075321420017568841019388411809856243453152742401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanP6_exact : (q11EdgeS005G020082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G020082P05AtanP6 = N3.frac (52061030672626044534024494271030077248873997794831511252682822283066998967075321420017568841019388411809856243453152742401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5027acb5d43caec3
  have hBridge2 : q11EdgeS005G020082P05AtanP5 = N3.frac (269418430278925092785534955924172568917597745850786711236947826788165009562243300618244191733503552001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6875b94dd5e4797b
  have hBridge3 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13900893951 : Int) * (13900893951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (193234852636948390401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P05AtanDown ^ 2) = (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanDown) := pow_two q11EdgeS005G020082P05AtanDown
  have hBridge10 : (q11EdgeS005G020082P05AtanDown ^ 2) = N3.frac (193234852636948390401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269418430278925092785534955924172568917597745850786711236947826788165009562243300618244191733503552001 : Int) * (193234852636948390401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (52061030672626044534024494271030077248873997794831511252682822283066998967075321420017568841019388411809856243453152742401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P05AtanP5 * (q11EdgeS005G020082P05AtanDown ^ 2)) = N3.frac (52061030672626044534024494271030077248873997794831511252682822283066998967075321420017568841019388411809856243453152742401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52061030672626044534024494271030077248873997794831511252682822283066998967075321420017568841019388411809856243453152742401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (52061030672626044534024494271030077248873997794831511252682822283066998967075321420017568841019388411809856243453152742401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P05AtanP5 * (q11EdgeS005G020082P05AtanDown ^ 2)) = q11EdgeS005G020082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P05AtanDown ^ 2) 5 q11EdgeS005G020082P05AtanP5 q11EdgeS005G020082P05AtanP6 q11EdgeS005G020082P05AtanP5_exact hBridge19
def q11EdgeS005G020082P05AtanSeries : QI := ⟨((31025840323237524717725277641218683025091033695135537717678411204932527590196738563267834587267755138660208873986878707767072798247237041594559664402962176823 : Rat) / (715 * 2 ^ 520)), ((31025840325469574931201291693091824637005959892293456169260956050677350626005201383302414597999897607814811412690986707293553752801520191931824747720392451273 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G020082P05AtanShifted : QI := ⟨((111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551 : Rat) / (68187713623046875 * 2 ^ 520)), ((22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS005G020082P05AtanPositive : QI := ⟨((111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551 : Rat) / (68187713623046875 * 2 ^ 520)), ((22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS005G020082P05AtanValue : QI := ⟨((-261843045335 : Rat) / 549755813888), ((-130921522667 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_733e20ab12d5b28d : q11EdgeS005G020082P05AtanSeries.lo = N3.frac (31025840323237524717725277641218683025091033695135537717678411204932527590196738563267834587267755138660208873986878707767072798247237041594559664402962176823) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a429e0cc533ce2b2 : q11EdgeS005G020082P05AtanSeries.hi = N3.frac (31025840325469574931201291693091824637005959892293456169260956050677350626005201383302414597999897607814811412690986707293553752801520191931824747720392451273) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanSeries_exact : atser q11EdgeS005G020082P05AtanRatio = q11EdgeS005G020082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082P05AtanRatio q11EdgeS005G020082P05AtanDown q11EdgeS005G020082P05AtanUp q11EdgeS005G020082P05AtanH0 q11EdgeS005G020082P05AtanP6 q11EdgeS005G020082P05AtanSeries
    q11EdgeS005G020082P05AtanDown_exact q11EdgeS005G020082P05AtanUp_exact q11EdgeS005G020082P05AtanH0_exact q11EdgeS005G020082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P05AtanDown = N3.frac (13900893951) (1099511627776) := by simp only [q11EdgeS005G020082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P05AtanUp = N3.frac (54300367) (4294967296) := by simp only [q11EdgeS005G020082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P05AtanH0 = N3.frac (142016176989504009844916631778115964456281419701772895531071177423408879285957622360693954977187807554403995663326635060731) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f2ca633a42332df
  have hBridge7 : q11EdgeS005G020082P05AtanP6 = N3.frac (52061030672626044534024494271030077248873997794831511252682822283066998967075321420017568841019388411809856243453152742401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5027acb5d43caec3
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13900893951 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G020082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (13900893951 : Int) * (142016176989504009844916631778115964456281419701772895531071177423408879285957622360693954977187807554403995663326635060731 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (1974151815657541680943446054783706584486853391086067067463622262795512255865857511916112938904656337023966606726567453852900075538181 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanH0) = N3.frac (1974151815657541680943446054783706584486853391086067067463622262795512255865857511916112938904656337023966606726567453852900075538181) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13900893951 : Int) * (52061030672626044534024494271030077248873997794831511252682822283066998967075321420017568841019388411809856243453152742401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (723694866359932843748077706097996155367935277507360693836607076796294055669140583688902953015852497047447127616797514308721122116351 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanP6) = N3.frac (723694866359932843748077706097996155367935277507360693836607076796294055669140583688902953015852497047447127616797514308721122116351) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (723694866359932843748077706097996155367935277507360693836607076796294055669140583688902953015852497047447127616797514308721122116351 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (723694866359932843748077706097996155367935277507360693836607076796294055669140583688902953015852497047447127616797514308721122116351 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanP6) / (13 : Rat)) = N3.frac (723694866359932843748077706097996155367935277507360693836607076796294055669140583688902953015852497047447127616797514308721122116351) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((1974151815657541680943446054783706584486853391086067067463622262795512255865857511916112938904656337023966606726567453852900075538181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (723694866359932843748077706097996155367935277507360693836607076796294055669140583688902953015852497047447127616797514308721122116351 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (31025840323237524717725277641218683025091033695135537717678411204932527590196738563267834587267755138660208873986878707767072798247237041594559664402962176823 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanH0) - ((q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanP6) / (13 : Rat))) = N3.frac (31025840323237524717725277641218683025091033695135537717678411204932527590196738563267834587267755138660208873986878707767072798247237041594559664402962176823) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((1974151815657541680943446054783706584486853391086067067463622262795512255865857511916112938904656337023966606726567453852900075538181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (723694866359932843748077706097996155367935277507360693836607076796294055669140583688902953015852497047447127616797514308721122116351 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (31025840323237524717725357247653982617703845983683208497255501677813053399873060590046282179613878744124414653311710451541748017431274889321133623726394975433 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanH0) + ((q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanP6) / (13 : Rat))) = N3.frac (31025840323237524717725357247653982617703845983683208497255501677813053399873060590046282179613878744124414653311710451541748017431274889321133623726394975433) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((54300367 : Int) * 1099511627776 - (13900893951 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G020082P05AtanUp - q11EdgeS005G020082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((31025840323237524717725357247653982617703845983683208497255501677813053399873060590046282179613878744124414653311710451541748017431274889321133623726394975433 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (31025840325469574931201291693091824637005959892293456169260956050677350626005201383302414597999897607814811412690986707293553752801520191931824747720392451273 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanH0) + ((q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P05AtanUp - q11EdgeS005G020082P05AtanDown)) = N3.frac (31025840325469574931201291693091824637005959892293456169260956050677350626005201383302414597999897607814811412690986707293553752801520191931824747720392451273) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G020082P05AtanSeries.lo = N3.frac (31025840323237524717725277641218683025091033695135537717678411204932527590196738563267834587267755138660208873986878707767072798247237041594559664402962176823) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_733e20ab12d5b28d
  have hBridge52 : q11EdgeS005G020082P05AtanSeries.hi = N3.frac (31025840325469574931201291693091824637005959892293456169260956050677350626005201383302414597999897607814811412690986707293553752801520191931824747720392451273) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a429e0cc533ce2b2
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (31025840323237524717725277641218683025091033695135537717678411204932527590196738563267834587267755138660208873986878707767072798247237041594559664402962176823 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (31025840323237524717725277641218683025091033695135537717678411204932527590196738563267834587267755138660208873986878707767072798247237041594559664402962176823 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanH0) - ((q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanP6) / (13 : Rat))) = q11EdgeS005G020082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (31025840325469574931201291693091824637005959892293456169260956050677350626005201383302414597999897607814811412690986707293553752801520191931824747720392451273 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (31025840325469574931201291693091824637005959892293456169260956050677350626005201383302414597999897607814811412690986707293553752801520191931824747720392451273 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanH0) + ((q11EdgeS005G020082P05AtanDown * q11EdgeS005G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P05AtanUp - q11EdgeS005G020082P05AtanDown)) = q11EdgeS005G020082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d0d682e7c28cb97a : q11EdgeS005G020082P05AtanShifted.lo = N3.frac (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff022fa23b5aaf1a : q11EdgeS005G020082P05AtanShifted.hi = N3.frac (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanShifted_exact : atanS q11EdgeS005G020082P05AtanReduced = q11EdgeS005G020082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082P05AtanReduced q11EdgeS005G020082P05AtanRatio q11EdgeS005G020082P05AtanIndex q11EdgeS005G020082P05AtanSeries q11EdgeS005G020082P05AtanShifted
    q11EdgeS005G020082P05AtanIndex_exact q11EdgeS005G020082P05AtanRatio_exact q11EdgeS005G020082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P05AtanSeries.lo = N3.frac (31025840323237524717725277641218683025091033695135537717678411204932527590196738563267834587267755138660208873986878707767072798247237041594559664402962176823) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_733e20ab12d5b28d
  have hBridge9 : q11EdgeS005G020082P05AtanSeries.hi = N3.frac (31025840325469574931201291693091824637005959892293456169260956050677350626005201383302414597999897607814811412690986707293553752801520191931824747720392451273) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a429e0cc533ce2b2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (31025840323237524717725277641218683025091033695135537717678411204932527590196738563267834587267755138660208873986878707767072798247237041594559664402962176823 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G020082P05AtanSeries.lo) = N3.frac (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (31025840325469574931201291693091824637005959892293456169260956050677350626005201383302414597999897607814811412690986707293553752801520191931824747720392451273 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G020082P05AtanSeries.hi) = N3.frac (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082P05AtanShifted.lo = N3.frac (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0d682e7c28cb97a
  have hBridge21 : q11EdgeS005G020082P05AtanShifted.hi = N3.frac (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff022fa23b5aaf1a
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G020082P05AtanSeries.lo) = q11EdgeS005G020082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G020082P05AtanSeries.hi) = q11EdgeS005G020082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_66da0afcc0aa46d8 : q11EdgeS005G020082P05AtanPositive.lo = N3.frac (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95fa5c8ffac6a654 : q11EdgeS005G020082P05AtanPositive.hi = N3.frac (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P05AtanPositive_exact : atanP q11EdgeS005G020082P05AtanMagnitude = q11EdgeS005G020082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082P05AtanMagnitude q11EdgeS005G020082P05AtanReduced q11EdgeS005G020082P05AtanShifted q11EdgeS005G020082P05AtanPositive
    q11EdgeS005G020082P05AtanReduced_exact q11EdgeS005G020082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P05AtanMagnitude = N3.frac (437896617691533021799) (848794734525000000000) := by simp only [q11EdgeS005G020082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (848794734525000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (437896617691533021799 : Int) * 1 ≤ (1 : Int) * 848794734525000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P05AtanShifted.lo = N3.frac (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0d682e7c28cb97a
  have hBridge10 : q11EdgeS005G020082P05AtanShifted.hi = N3.frac (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff022fa23b5aaf1a
  have hBridge11 : q11EdgeS005G020082P05AtanPositive.lo = N3.frac (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66da0afcc0aa46d8
  have hBridge12 : q11EdgeS005G020082P05AtanPositive.hi = N3.frac (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95fa5c8ffac6a654
  have hInt13 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G020082P05AtanShifted.lo = q11EdgeS005G020082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt19 : (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G020082P05AtanShifted.hi = q11EdgeS005G020082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G020082P05AtanValue_exact : atanI q11EdgeS005G020082P05AtanArgument = q11EdgeS005G020082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082P05AtanArgument q11EdgeS005G020082P05AtanMagnitude q11EdgeS005G020082P05AtanPositive q11EdgeS005G020082P05AtanValue
    q11EdgeS005G020082P05AtanMagnitude_exact q11EdgeS005G020082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P05AtanArgument = N3.frac (-437896617691533021799) (848794734525000000000) := by simp only [q11EdgeS005G020082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (848794734525000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-437896617691533021799 : Int) * 1 < (0 : Int) * 848794734525000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P05AtanPositive.lo = N3.frac (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66da0afcc0aa46d8
  have hBridge10 : q11EdgeS005G020082P05AtanPositive.hi = N3.frac (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95fa5c8ffac6a654
  have hBridge11 : (-q11EdgeS005G020082P05AtanPositive.hi) = N3.frac (-22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437) (((13637542724609375 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt13 : (-523686090670 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (-22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11898573659400387937475572401368489579549767219569599670445576789184475096120654226021781394976518500781932006479370492851472323324121479638233212305669079269340059311013888 rfl
  have hInt14 : (-22294877061343835709600372308637729849306585405357656276812012236297854782525028445923636343038288989314193399394379789232431192552534712224421997394754566115095973983198437 : Int) * 1099511627776 < ((-523686090670 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34910912033514440803713040263266178297148214038846226819165489774590238192466191908808980925283910946475747576544738522580334445282039641024364732222407720730659940688986111 rfl
  have hBridge15 : (rdn (-q11EdgeS005G020082P05AtanPositive.hi)) = N3.frac (-523686090670) 1099511627776 := root129_rdn_cert (-523686090670 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G020082P05AtanPositive.lo) = N3.frac (-111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551) (((68187713623046875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((-523686090668 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (-111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59492868554348156074998765665962476365003241961777395488214538500001498789124127003710903729455223675183694117399712815606923839442121813718227027267568464692187669068775423 rfl
  have hInt19 : (-111474385306506313651615697906468961347418227116354558265587354580771151933897135532278798427876381040112263230126140698507158672544631420439361555383947298176016672673820551 : Int) * 1099511627776 ≤ (-523686090668 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 174554559910225987630944297657210863018486664330301736959840794318872067653810103670442907871846923561104703797720832261552110003588683789594762695372815535307812330931224576 rfl
  have hBridge20 : (rup (-q11EdgeS005G020082P05AtanPositive.lo)) = N3.frac (-523686090668) 1099511627776 := root129_rup_cert (-523686090668 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G020082P05AtanValue.lo = N3.frac (-261843045335) (549755813888) := by simp only [q11EdgeS005G020082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G020082P05AtanValue.hi = N3.frac (-130921522667) (274877906944) := by simp only [q11EdgeS005G020082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-523686090670 : Int) * 549755813888 = (-261843045335 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G020082P05AtanPositive.hi)) = q11EdgeS005G020082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-523686090668 : Int) * 274877906944 = (-130921522667 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G020082P05AtanPositive.lo)) = q11EdgeS005G020082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G020082P05 : EV := ⟨⟨((13163352287 : Rat) / 1099511627776), ((6581676145 : Rat) / 549755813888)⟩, ⟨((114342944111 : Rat) / 2199023255552), ((114342944113 : Rat) / 2199023255552)⟩, ⟨((-261843045335 : Rat) / 549755813888), ((-130921522667 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G020082P05AtU_exact : edge q11EdgeS005G020082P05U q11EdgeS005G020082Y = q11EdgeS005G020082P05 := by
  refine q11Edge082_exact q11EdgeS005G020082P05U q11EdgeS005G020082Y q11EdgeS005G020082P05LogArgument q11EdgeS005G020082P05AtanArgument q11EdgeS005G020082P05LogValue q11EdgeS005G020082P05AtanValue q11EdgeS005G020082P05
    q11EdgeS005G020082P05LogArgument_exact q11EdgeS005G020082P05AtanArgument_exact q11EdgeS005G020082P05LogValue_exact q11EdgeS005G020082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P05U = N3.frac (-5692656029989929283387) (11787120591094351622500) := by simp only [q11EdgeS005G020082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (11787120591094351622500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-5692656029989929283387 : Int) * 1 < (0 : Int) * 11787120591094351622500 := by decide +kernel
  have hBridge19 : q11EdgeS005G020082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082P05LogValue.lo = N3.frac (114342944111) (1099511627776) := by simp only [q11EdgeS005G020082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082P05LogValue.hi = N3.frac (114342944113) (1099511627776) := by simp only [q11EdgeS005G020082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (114342944111 : Int) * (2199023255552 : Int) = (114342944111 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.lo) = N3.frac (114342944111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (114342944113 : Int) * (2199023255552 : Int) = (114342944113 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.hi) = N3.frac (114342944113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082P05AtanValue.lo = N3.frac (-261843045335) (549755813888) := by simp only [q11EdgeS005G020082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082P05AtanValue.hi = N3.frac (-130921522667) (274877906944) := by simp only [q11EdgeS005G020082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((114342944113 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2084680311439 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2084680311439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-5692656029989929283387 : Int) * (-2084680311439 : Int) * (25920152295812315683308563333120000 : Int) = (11867367945514507102524797248763893 : Int) * 11787120591094351622500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.hi) - (1 : Rat))) = N3.frac (11867367945514507102524797248763893) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (-261843045335 : Int) * (20250118981103371627584815104 : Int) = (-9028946799938766378066796875 : Int) * 4714848236437740649 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082P05AtanValue.lo) = N3.frac (-9028946799938766378066796875) (20250118981103371627584815104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((11867367945514507102524797248763893 : Int) * 20250118981103371627584815104 + (-9028946799938766378066796875 : Int) * 25920152295812315683308563333120000) * (25920152295812315683308563333120000 : Int) = (310316041592886138599297248763893 : Int) * 25920152295812315683308563333120000 * 20250118981103371627584815104 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P05AtanValue.lo)) = N3.frac (310316041592886138599297248763893) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((114342944111 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2084680311441 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2084680311441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11787120591094351622500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-5692656029989929283387 : Int) * (-2084680311441 : Int) * (25920152295812315683308563333120000 : Int) = (11867367945525892414584777107330667 : Int) * 11787120591094351622500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.lo) - (1 : Rat))) = N3.frac (11867367945525892414584777107330667) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (10125059490551685813792407552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (-130921522667 : Int) * (10125059490551685813792407552 : Int) = (-4514473399952142045988359375 : Int) * 4714848236437740649 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082P05AtanValue.hi) = N3.frac (-4514473399952142045988359375) (10125059490551685813792407552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (10125059490551685813792407552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((11867367945525892414584777107330667 : Int) * 10125059490551685813792407552 + (-4514473399952142045988359375 : Int) * 25920152295812315683308563333120000) * (25920152295812315683308563333120000 : Int) = (310316041648408776854577107330667 : Int) * 25920152295812315683308563333120000 * 10125059490551685813792407552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P05AtanValue.hi)) = N3.frac (310316041648408776854577107330667) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25920152295812315683308563333120000 : Nat) := by decide +kernel
  have hInt79 : (13163352287 : Int) * 25920152295812315683308563333120000 ≤ (310316041592886138599297248763893 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (310316041592886138599297248763893 : Int) * 1099511627776 < ((13163352287 : Int)+1) * 25920152295812315683308563333120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P05AtanValue.lo))) = N3.frac (13163352287) 1099511627776 := root129_rdn_cert (13163352287 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25920152295812315683308563333120000 : Nat) := by decide +kernel
  have hInt83 : ((13163352290 : Int)-1) * 25920152295812315683308563333120000 < (310316041648408776854577107330667 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (310316041648408776854577107330667 : Int) * 1099511627776 ≤ (13163352290 : Int) * 25920152295812315683308563333120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P05AtanValue.hi))) = N3.frac (13163352290) 1099511627776 := root129_rup_cert (13163352290 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082P05.g.lo = N3.frac (13163352287) (1099511627776) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (13163352287 : Int) * 1099511627776 = (13163352287 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P05AtanValue.lo))) = q11EdgeS005G020082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082P05.g.hi = N3.frac (6581676145) (549755813888) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (13163352290 : Int) * 549755813888 = (6581676145 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P05AtanValue.hi))) = q11EdgeS005G020082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082P05.l.lo = N3.frac (114342944111) (2199023255552) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (114342944111 : Int) * 2199023255552 = (114342944111 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.lo) = q11EdgeS005G020082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082P05.l.hi = N3.frac (114342944113) (2199023255552) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (114342944113 : Int) * 2199023255552 = (114342944113 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P05LogValue.hi) = q11EdgeS005G020082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082P05.a.lo = N3.frac (-261843045335) (549755813888) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-261843045335 : Int) * 549755813888 = (-261843045335 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082P05AtanValue.lo = q11EdgeS005G020082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082P05.a.hi = N3.frac (-130921522667) (274877906944) := by simp only [q11EdgeS005G020082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-130921522667 : Int) * 274877906944 = (-130921522667 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082P05AtanValue.hi = q11EdgeS005G020082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082P05_exact : edge (q11EdgeS005G020082X - pinnedEdge 5) q11EdgeS005G020082Y = q11EdgeS005G020082P05 := by
  rw [q11EdgeS005G020082P05U_exact]
  exact q11EdgeS005G020082P05AtU_exact

end Li2Lean.P0.Q11Data
end
