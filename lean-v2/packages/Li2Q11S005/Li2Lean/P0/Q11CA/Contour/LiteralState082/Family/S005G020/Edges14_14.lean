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

def q11EdgeS005G020082E0U : Rat := ((9242148974435256772601 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082E0LogArgument : Rat := ((572443208583233561980353715380843038624305201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082E0AtanArgument : Rat := ((9242148974435256772601 : Rat) / 22068663097650000000000)
theorem q11EdgeS005G020082E0U_exact : q11EdgeS005G020082X = q11EdgeS005G020082E0U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E0U = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9242148974435256772601 : Int) * 23574241182188703245000 = (9242148974435256772601 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082X = q11EdgeS005G020082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G020082E0LogArgument_exact : q11EdgeS005G020082E0U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082E0LogArgument := by
  have hBridge1 : q11EdgeS005G020082E0U = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9242148974435256772601 : Int) * (9242148974435256772601 : Int) * (555744847316001828742947680094673530025000000 : Int) = (85417317665654668544831215380843038624305201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E0U * q11EdgeS005G020082E0U) = N3.frac (85417317665654668544831215380843038624305201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0U ^ 2) = (q11EdgeS005G020082E0U * q11EdgeS005G020082E0U) := pow_two q11EdgeS005G020082E0U
  have hBridge8 : (q11EdgeS005G020082E0U ^ 2) = N3.frac (85417317665654668544831215380843038624305201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4413732619530000000 : Int) * (4413732619530000000 : Int) * (22229793892640073149717907203786941201 : Int) = (19481035636703155737420900000000000000 : Int) * 4714848236437740649 * 4714848236437740649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G020082Y * q11EdgeS005G020082Y) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G020082Y ^ 2) = (q11EdgeS005G020082Y * q11EdgeS005G020082Y) := pow_two q11EdgeS005G020082Y
  have hBridge16 : (q11EdgeS005G020082Y ^ 2) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := hBridge15.trans hBridge14
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((85417317665654668544831215380843038624305201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (572443208583233561980353715380843038624305201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082E0U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (572443208583233561980353715380843038624305201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082E0LogArgument = N3.frac (572443208583233561980353715380843038624305201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (572443208583233561980353715380843038624305201 : Int) * 555744847316001828742947680094673530025000000 = (572443208583233561980353715380843038624305201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082E0U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082E0AtanArgument_exact : q11EdgeS005G020082E0U / q11EdgeS005G020082Y = q11EdgeS005G020082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G020082E0U = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (9242148974435256772601 : Int) * 4714848236437740649 * (22068663097650000000000 : Int) = (9242148974435256772601 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E0U / q11EdgeS005G020082Y) = N3.frac (9242148974435256772601) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082E0AtanArgument = N3.frac (9242148974435256772601) (22068663097650000000000) := by simp only [q11EdgeS005G020082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9242148974435256772601 : Int) * 22068663097650000000000 = (9242148974435256772601 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082E0U / q11EdgeS005G020082Y) = q11EdgeS005G020082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082E0LogK : Int := 0
def q11EdgeS005G020082E0LogDown : Rat := ((283137111895 : Rat) / 274877906944)
def q11EdgeS005G020082E0LogUp : Rat := ((1132548447581 : Rat) / 1099511627776)
def q11EdgeS005G020082E0LogY : Rat := ((8259204951 : Rat) / 558015018839)
theorem q11EdgeS005G020082E0LogK_exact : logRed q11EdgeS005G020082E0LogArgument = q11EdgeS005G020082E0LogK := by
  have hBridge1 : q11EdgeS005G020082E0LogArgument = N3.frac (572443208583233561980353715380843038624305201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-45771661665817912435692974044920832060265199 : Int) * 572443208583233561980353715380843038624305201 + (47146954205170480440229601022316077277510447 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082E0LogArgument.num = (572443208583233561980353715380843038624305201 : Int) ∧ q11EdgeS005G020082E0LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (-45771661665817912435692974044920832060265199) (47146954205170480440229601022316077277510447) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 572443208583233561980353715380843038624305201 := by decide +kernel
  have hInt6 : (572443208583233561980353715380843038624305201 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 572443208583233561980353715380843038624305201 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 555744847316001828742947680094673530025000000 := by decide +kernel
  have hInt9 : (555744847316001828742947680094673530025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 555744847316001828742947680094673530025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (572443208583233561980353715380843038624305201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (572443208583233561980353715380843038624305201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082E0LogArgument / pow2z (0 : Int)) = N3.frac (572443208583233561980353715380843038624305201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (572443208583233561980353715380843038624305201 : Int) * 3 ≤ (4 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082E0LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 555744847316001828742947680094673530025000000 ≤ (572443208583233561980353715380843038624305201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082E0LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082E0LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 572443208583233561980353715380843038624305201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082E0LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G020082E0LogDown_exact : rdn (q11EdgeS005G020082E0LogArgument / pow2z q11EdgeS005G020082E0LogK) = q11EdgeS005G020082E0LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G020082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E0LogArgument = N3.frac (572443208583233561980353715380843038624305201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (572443208583233561980353715380843038624305201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (572443208583233561980353715380843038624305201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E0LogArgument / pow2z q11EdgeS005G020082E0LogK) = N3.frac (572443208583233561980353715380843038624305201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555744847316001828742947680094673530025000000 : Nat) := by decide +kernel
  have hInt17 : (1132548447580 : Int) * 555744847316001828742947680094673530025000000 ≤ (572443208583233561980353715380843038624305201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (572443208583233561980353715380843038624305201 : Int) * 1099511627776 < ((1132548447580 : Int)+1) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082E0LogArgument / pow2z q11EdgeS005G020082E0LogK)) = N3.frac (1132548447580) 1099511627776 := root129_rdn_cert (1132548447580 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082E0LogDown = N3.frac (283137111895) (274877906944) := by simp only [q11EdgeS005G020082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1132548447580 : Int) * 274877906944 = (283137111895 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082E0LogArgument / pow2z q11EdgeS005G020082E0LogK)) = q11EdgeS005G020082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082E0LogUp_exact : rup (q11EdgeS005G020082E0LogArgument / pow2z q11EdgeS005G020082E0LogK) = q11EdgeS005G020082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G020082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E0LogArgument = N3.frac (572443208583233561980353715380843038624305201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (572443208583233561980353715380843038624305201 : Int) * 1 * (555744847316001828742947680094673530025000000 : Int) = (572443208583233561980353715380843038624305201 : Int) * 555744847316001828742947680094673530025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E0LogArgument / pow2z q11EdgeS005G020082E0LogK) = N3.frac (572443208583233561980353715380843038624305201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (555744847316001828742947680094673530025000000 : Nat) := by decide +kernel
  have hInt17 : ((1132548447581 : Int)-1) * 555744847316001828742947680094673530025000000 < (572443208583233561980353715380843038624305201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (572443208583233561980353715380843038624305201 : Int) * 1099511627776 ≤ (1132548447581 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082E0LogArgument / pow2z q11EdgeS005G020082E0LogK)) = N3.frac (1132548447581) 1099511627776 := root129_rup_cert (1132548447581 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082E0LogUp = N3.frac (1132548447581) (1099511627776) := by simp only [q11EdgeS005G020082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1132548447581 : Int) * 1099511627776 = (1132548447581 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082E0LogArgument / pow2z q11EdgeS005G020082E0LogK)) = q11EdgeS005G020082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082E0LogY_exact : logCoordinate q11EdgeS005G020082E0LogDown = q11EdgeS005G020082E0LogY := by
  have hBridge1 : q11EdgeS005G020082E0LogDown = N3.frac (283137111895) (274877906944) := by simp only [q11EdgeS005G020082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((283137111895 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (8259204951 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082E0LogDown - (1 : Rat)) = N3.frac (8259204951) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((283137111895 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (558015018839 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082E0LogDown + (1 : Rat)) = N3.frac (558015018839) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8259204951 : Int) * 274877906944 * (558015018839 : Int) = (8259204951 : Int) * 274877906944 * (558015018839 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082E0LogDown - (1 : Rat)) / (q11EdgeS005G020082E0LogDown + (1 : Rat))) = N3.frac (8259204951) (558015018839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082E0LogDown = ((q11EdgeS005G020082E0LogDown - (1 : Rat)) / (q11EdgeS005G020082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082E0LogDown = N3.frac (8259204951) (558015018839) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8259204951 : Int) * 558015018839 = (8259204951 : Int) * 558015018839 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082E0LogDown = q11EdgeS005G020082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082E0LogH0 : Rat := ((1127071132838462483224986820556829306569090393413805842344887768293220708868539951352028091396937807576416762914954198732 : Rat) / 1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385)
def q11EdgeS005G020082E0LogH1 : Rat := ((3619802900271383060815821133170245716209392064363542006975739385713780384782574603264138484988641 : Rat) / 10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555)
def q11EdgeS005G020082E0LogH2 : Rat := ((2325059212855636217675312119056500757166703248122866059433598273842464352 : Rat) / 11623476921703521954286641211119733810633289208785423082458101140336519985)
def q11EdgeS005G020082E0LogH3 : Rat := ((1066719521568126805781229472901811239170584411671 : Rat) / 7465764342695174048298809618534072179491697752557)
def q11EdgeS005G020082E0LogH4 : Rat := ((3425802303946588380198740 : Rat) / 30826695363739062965884179)
def q11EdgeS005G020082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082E0LogP1 : Rat := ((68214466422622912401 : Rat) / 311380761249889524907921)
def q11EdgeS005G020082E0LogP2 : Rat := ((4653213429323148756208111818303319584801 : Rat) / 96957978476560701925958566474468469863528542241)
def q11EdgeS005G020082E0LogP3 : Rat := ((317416471231861945367294434070282917416958592600860714017201 : Rat) / 30190849147281875205939327821090217689956595347494605408982080883990961)
def q11EdgeS005G020082E0LogP4 : Rat := ((21652395218833298305008891181964079060979977023173273219659885326959851030209601 : Rat) / 9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081)
def q11EdgeS005G020082E0LogP5 : Rat := ((1477006586624464914735702892209462881847876905445213624830750774156560589014756165872347808092162001 : Rat) / 2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601)
def q11EdgeS005G020082E0LogP6 : Rat := ((100753216209287441969122757870568968113476193197134034091557482109754443853718098445821887881121183131244606283323874401 : Rat) / 911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521)
theorem q11EdgeS005G020082E0LogH6_exact : hsum (q11EdgeS005G020082E0LogY ^ 2) 6 0 = q11EdgeS005G020082E0LogH6 := by
  have hBridge1 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge8 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082E0LogH5_exact : hsum (q11EdgeS005G020082E0LogY ^ 2) 5 1 = q11EdgeS005G020082E0LogH5 := by
  have hBridge1 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge8 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68214466422622912401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 311380761249889524907921 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH6)) = q11EdgeS005G020082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 5 0 q11EdgeS005G020082E0LogH6 q11EdgeS005G020082E0LogH5 q11EdgeS005G020082E0LogH6_exact hBridge32
theorem q11EdgeS005G020082E0LogH4_exact : hsum (q11EdgeS005G020082E0LogY ^ 2) 4 2 = q11EdgeS005G020082E0LogH4 := by
  have hBridge1 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge8 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E0LogH4 = N3.frac (3425802303946588380198740) (30826695363739062965884179) := by simp only [q11EdgeS005G020082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3425188373748784773987131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68214466422622912401 : Int) * (1 : Int) * (3425188373748784773987131 : Int) = (68214466422622912401 : Int) * 311380761249889524907921 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH5) = N3.frac (68214466422622912401) (3425188373748784773987131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3425188373748784773987131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30826695363739062965884179 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3425188373748784773987131 + (68214466422622912401 : Int) * 9) * (30826695363739062965884179 : Int) = (3425802303946588380198740 : Int) * 9 * 3425188373748784773987131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH5)) = N3.frac (3425802303946588380198740) (30826695363739062965884179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30826695363739062965884179 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30826695363739062965884179 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3425802303946588380198740 : Int) * 30826695363739062965884179 = (3425802303946588380198740 : Int) * 30826695363739062965884179 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH5)) = q11EdgeS005G020082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 4 1 q11EdgeS005G020082E0LogH5 q11EdgeS005G020082E0LogH4 q11EdgeS005G020082E0LogH5_exact hBridge32
theorem q11EdgeS005G020082E0LogH3_exact : hsum (q11EdgeS005G020082E0LogY ^ 2) 3 3 = q11EdgeS005G020082E0LogH3 := by
  have hBridge1 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge8 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E0LogH3 = N3.frac (1066719521568126805781229472901811239170584411671) (7465764342695174048298809618534072179491697752557) := by simp only [q11EdgeS005G020082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E0LogH4 = N3.frac (3425802303946588380198740) (30826695363739062965884179) := by simp only [q11EdgeS005G020082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30826695363739062965884179 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1066537763242167721185544231219153168498813964651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68214466422622912401 : Int) * (3425802303946588380198740 : Int) * (1066537763242167721185544231219153168498813964651 : Int) = (25965475137012085097891668951152953110063860 : Int) * 311380761249889524907921 * 30826695363739062965884179 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH4) = N3.frac (25965475137012085097891668951152953110063860) (1066537763242167721185544231219153168498813964651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1066537763242167721185544231219153168498813964651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7465764342695174048298809618534072179491697752557 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1066537763242167721185544231219153168498813964651 + (25965475137012085097891668951152953110063860 : Int) * 7) * (7465764342695174048298809618534072179491697752557 : Int) = (1066719521568126805781229472901811239170584411671 : Int) * 7 * 1066537763242167721185544231219153168498813964651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH4)) = N3.frac (1066719521568126805781229472901811239170584411671) (7465764342695174048298809618534072179491697752557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7465764342695174048298809618534072179491697752557 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7465764342695174048298809618534072179491697752557 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1066719521568126805781229472901811239170584411671 : Int) * 7465764342695174048298809618534072179491697752557 = (1066719521568126805781229472901811239170584411671 : Int) * 7465764342695174048298809618534072179491697752557 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH4)) = q11EdgeS005G020082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 3 2 q11EdgeS005G020082E0LogH4 q11EdgeS005G020082E0LogH3 q11EdgeS005G020082E0LogH4_exact hBridge32
theorem q11EdgeS005G020082E0LogH2_exact : hsum (q11EdgeS005G020082E0LogY ^ 2) 2 4 = q11EdgeS005G020082E0LogH2 := by
  have hBridge1 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge8 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E0LogH2 = N3.frac (2325059212855636217675312119056500757166703248122866059433598273842464352) (11623476921703521954286641211119733810633289208785423082458101140336519985) := by simp only [q11EdgeS005G020082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E0LogH3 = N3.frac (1066719521568126805781229472901811239170584411671) (7465764342695174048298809618534072179491697752557) := by simp only [q11EdgeS005G020082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7465764342695174048298809618534072179491697752557 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2324695384340704390857328242223946762126657841757084616491620228067303997 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68214466422622912401 : Int) * (1066719521568126805781229472901811239170584411671 : Int) * (2324695384340704390857328242223946762126657841757084616491620228067303997 : Int) = (72765702986365363596775366510799008009081273156288588395609155032071 : Int) * 311380761249889524907921 * 7465764342695174048298809618534072179491697752557 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH3) = N3.frac (72765702986365363596775366510799008009081273156288588395609155032071) (2324695384340704390857328242223946762126657841757084616491620228067303997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2324695384340704390857328242223946762126657841757084616491620228067303997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11623476921703521954286641211119733810633289208785423082458101140336519985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2324695384340704390857328242223946762126657841757084616491620228067303997 + (72765702986365363596775366510799008009081273156288588395609155032071 : Int) * 5) * (11623476921703521954286641211119733810633289208785423082458101140336519985 : Int) = (2325059212855636217675312119056500757166703248122866059433598273842464352 : Int) * 5 * 2324695384340704390857328242223946762126657841757084616491620228067303997 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH3)) = N3.frac (2325059212855636217675312119056500757166703248122866059433598273842464352) (11623476921703521954286641211119733810633289208785423082458101140336519985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11623476921703521954286641211119733810633289208785423082458101140336519985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11623476921703521954286641211119733810633289208785423082458101140336519985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2325059212855636217675312119056500757166703248122866059433598273842464352 : Int) * 11623476921703521954286641211119733810633289208785423082458101140336519985 = (2325059212855636217675312119056500757166703248122866059433598273842464352 : Int) * 11623476921703521954286641211119733810633289208785423082458101140336519985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH3)) = q11EdgeS005G020082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 2 3 q11EdgeS005G020082E0LogH3 q11EdgeS005G020082E0LogH2 q11EdgeS005G020082E0LogH3_exact hBridge32
theorem q11EdgeS005G020082E0LogH1_exact : hsum (q11EdgeS005G020082E0LogY ^ 2) 1 5 = q11EdgeS005G020082E0LogH1 := by
  have hBridge1 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge8 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E0LogH1 = N3.frac (3619802900271383060815821133170245716209392064363542006975739385713780384782574603264138484988641) (10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555) := by simp only [q11EdgeS005G020082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E0LogH2 = N3.frac (2325059212855636217675312119056500757166703248122866059433598273842464352) (11623476921703521954286641211119733810633289208785423082458101140336519985) := by simp only [q11EdgeS005G020082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11623476921703521954286641211119733810633289208785423082458101140336519985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3619327092250565208248658712962646264135798849751591545144481847636691143372000409303610701301185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68214466422622912401 : Int) * (2325059212855636217675312119056500757166703248122866059433598273842464352 : Int) * (3619327092250565208248658712962646264135798849751591545144481847636691143372000409303610701301185 : Int) = (158602673605950855720806735866484024531071537316820610419179359029747136858064653509261229152 : Int) * 311380761249889524907921 * 11623476921703521954286641211119733810633289208785423082458101140336519985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH2) = N3.frac (158602673605950855720806735866484024531071537316820610419179359029747136858064653509261229152) (3619327092250565208248658712962646264135798849751591545144481847636691143372000409303610701301185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3619327092250565208248658712962646264135798849751591545144481847636691143372000409303610701301185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3619327092250565208248658712962646264135798849751591545144481847636691143372000409303610701301185 + (158602673605950855720806735866484024531071537316820610419179359029747136858064653509261229152 : Int) * 3) * (10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555 : Int) = (3619802900271383060815821133170245716209392064363542006975739385713780384782574603264138484988641 : Int) * 3 * 3619327092250565208248658712962646264135798849751591545144481847636691143372000409303610701301185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH2)) = N3.frac (3619802900271383060815821133170245716209392064363542006975739385713780384782574603264138484988641) (10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3619802900271383060815821133170245716209392064363542006975739385713780384782574603264138484988641 : Int) * 10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555 = (3619802900271383060815821133170245716209392064363542006975739385713780384782574603264138484988641 : Int) * 10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH2)) = q11EdgeS005G020082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 1 4 q11EdgeS005G020082E0LogH2 q11EdgeS005G020082E0LogH1 q11EdgeS005G020082E0LogH2_exact hBridge32
theorem q11EdgeS005G020082E0LogH0_exact : hsum (q11EdgeS005G020082E0LogY ^ 2) 0 6 = q11EdgeS005G020082E0LogH0 := by
  have hBridge1 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge8 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082E0LogH0 = N3.frac (1127071132838462483224986820556829306569090393413805842344887768293220708868539951352028091396937807576416762914954198732) (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385) := by simp only [q11EdgeS005G020082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082E0LogH1 = N3.frac (3619802900271383060815821133170245716209392064363542006975739385713780384782574603264138484988641) (10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555) := by simp only [q11EdgeS005G020082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68214466422622912401 : Int) * (3619802900271383060815821133170245716209392064363542006975739385713780384782574603264138484988641 : Int) * (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 : Int) = (82307641132358431535091741796334409659568178198801352021798701527941731709979470361114387896698829828931092941012347 : Int) * 311380761249889524907921 * 10857981276751695624745976138887938792407396549254774635433445542910073430116001227910832103903555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH1) = N3.frac (82307641132358431535091741796334409659568178198801352021798701527941731709979470361114387896698829828931092941012347) (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 + (82307641132358431535091741796334409659568178198801352021798701527941731709979470361114387896698829828931092941012347 : Int) * 1) * (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 : Int) = (1127071132838462483224986820556829306569090393413805842344887768293220708868539951352028091396937807576416762914954198732 : Int) * 1 * 1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH1)) = N3.frac (1127071132838462483224986820556829306569090393413805842344887768293220708868539951352028091396937807576416762914954198732) (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1127071132838462483224986820556829306569090393413805842344887768293220708868539951352028091396937807576416762914954198732 : Int) * 1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 = (1127071132838462483224986820556829306569090393413805842344887768293220708868539951352028091396937807576416762914954198732 : Int) * 1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082E0LogY ^ 2) * q11EdgeS005G020082E0LogH1)) = q11EdgeS005G020082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 0 5 q11EdgeS005G020082E0LogH1 q11EdgeS005G020082E0LogH0 q11EdgeS005G020082E0LogH1_exact hBridge32
theorem q11EdgeS005G020082E0LogP0_exact : (q11EdgeS005G020082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082E0LogP0 := by
  have hBridge1 : q11EdgeS005G020082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082E0LogP1_exact : (q11EdgeS005G020082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082E0LogP1 := by
  have hBridge1 : q11EdgeS005G020082E0LogP1 = N3.frac (68214466422622912401) (311380761249889524907921) := by simp only [q11EdgeS005G020082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge10 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (68214466422622912401 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 1 * 311380761249889524907921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E0LogP0 * (q11EdgeS005G020082E0LogY ^ 2)) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68214466422622912401 : Int) * 311380761249889524907921 = (68214466422622912401 : Int) * 311380761249889524907921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E0LogP0 * (q11EdgeS005G020082E0LogY ^ 2)) = q11EdgeS005G020082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 0 q11EdgeS005G020082E0LogP0 q11EdgeS005G020082E0LogP1 q11EdgeS005G020082E0LogP0_exact hBridge19
theorem q11EdgeS005G020082E0LogP2_exact : (q11EdgeS005G020082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082E0LogP2 := by
  have hBridge1 : q11EdgeS005G020082E0LogP2 = N3.frac (4653213429323148756208111818303319584801) (96957978476560701925958566474468469863528542241) := by simp only [q11EdgeS005G020082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E0LogP1 = N3.frac (68214466422622912401) (311380761249889524907921) := by simp only [q11EdgeS005G020082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge10 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge9.trans hBridge8
  have hInt11 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (96957978476560701925958566474468469863528542241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68214466422622912401 : Int) * (68214466422622912401 : Int) * (96957978476560701925958566474468469863528542241 : Int) = (4653213429323148756208111818303319584801 : Int) * 311380761249889524907921 * 311380761249889524907921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E0LogP1 * (q11EdgeS005G020082E0LogY ^ 2)) = N3.frac (4653213429323148756208111818303319584801) (96957978476560701925958566474468469863528542241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96957978476560701925958566474468469863528542241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (96957978476560701925958566474468469863528542241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4653213429323148756208111818303319584801 : Int) * 96957978476560701925958566474468469863528542241 = (4653213429323148756208111818303319584801 : Int) * 96957978476560701925958566474468469863528542241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E0LogP1 * (q11EdgeS005G020082E0LogY ^ 2)) = q11EdgeS005G020082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 1 q11EdgeS005G020082E0LogP1 q11EdgeS005G020082E0LogP2 q11EdgeS005G020082E0LogP1_exact hBridge19
theorem q11EdgeS005G020082E0LogP3_exact : (q11EdgeS005G020082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082E0LogP3 := by
  have hBridge1 : q11EdgeS005G020082E0LogP3 = N3.frac (317416471231861945367294434070282917416958592600860714017201) (30190849147281875205939327821090217689956595347494605408982080883990961) := by simp only [q11EdgeS005G020082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E0LogP2 = N3.frac (4653213429323148756208111818303319584801) (96957978476560701925958566474468469863528542241) := by simp only [q11EdgeS005G020082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge10 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge9.trans hBridge8
  have hInt11 : (96957978476560701925958566474468469863528542241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (30190849147281875205939327821090217689956595347494605408982080883990961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4653213429323148756208111818303319584801 : Int) * (68214466422622912401 : Int) * (30190849147281875205939327821090217689956595347494605408982080883990961 : Int) = (317416471231861945367294434070282917416958592600860714017201 : Int) * 96957978476560701925958566474468469863528542241 * 311380761249889524907921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E0LogP2 * (q11EdgeS005G020082E0LogY ^ 2)) = N3.frac (317416471231861945367294434070282917416958592600860714017201) (30190849147281875205939327821090217689956595347494605408982080883990961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30190849147281875205939327821090217689956595347494605408982080883990961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (30190849147281875205939327821090217689956595347494605408982080883990961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (317416471231861945367294434070282917416958592600860714017201 : Int) * 30190849147281875205939327821090217689956595347494605408982080883990961 = (317416471231861945367294434070282917416958592600860714017201 : Int) * 30190849147281875205939327821090217689956595347494605408982080883990961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E0LogP2 * (q11EdgeS005G020082E0LogY ^ 2)) = q11EdgeS005G020082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 2 q11EdgeS005G020082E0LogP2 q11EdgeS005G020082E0LogP3 q11EdgeS005G020082E0LogP2_exact hBridge19
theorem q11EdgeS005G020082E0LogP4_exact : (q11EdgeS005G020082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082E0LogP4 := by
  have hBridge1 : q11EdgeS005G020082E0LogP4 = N3.frac (21652395218833298305008891181964079060979977023173273219659885326959851030209601) (9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081) := by simp only [q11EdgeS005G020082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E0LogP3 = N3.frac (317416471231861945367294434070282917416958592600860714017201) (30190849147281875205939327821090217689956595347494605408982080883990961) := by simp only [q11EdgeS005G020082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge10 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge9.trans hBridge8
  have hInt11 : (30190849147281875205939327821090217689956595347494605408982080883990961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (317416471231861945367294434070282917416958592600860714017201 : Int) * (68214466422622912401 : Int) * (9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081 : Int) = (21652395218833298305008891181964079060979977023173273219659885326959851030209601 : Int) * 30190849147281875205939327821090217689956595347494605408982080883990961 * 311380761249889524907921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E0LogP3 * (q11EdgeS005G020082E0LogY ^ 2)) = N3.frac (21652395218833298305008891181964079060979977023173273219659885326959851030209601) (9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21652395218833298305008891181964079060979977023173273219659885326959851030209601 : Int) * 9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081 = (21652395218833298305008891181964079060979977023173273219659885326959851030209601 : Int) * 9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E0LogP3 * (q11EdgeS005G020082E0LogY ^ 2)) = q11EdgeS005G020082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 3 q11EdgeS005G020082E0LogP3 q11EdgeS005G020082E0LogP4 q11EdgeS005G020082E0LogP3_exact hBridge19
theorem q11EdgeS005G020082E0LogP5_exact : (q11EdgeS005G020082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082E0LogP5 := by
  have hBridge1 : q11EdgeS005G020082E0LogP5 = N3.frac (1477006586624464914735702892209462881847876905445213624830750774156560589014756165872347808092162001) (2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601) := by simp only [q11EdgeS005G020082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E0LogP4 = N3.frac (21652395218833298305008891181964079060979977023173273219659885326959851030209601) (9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081) := by simp only [q11EdgeS005G020082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge10 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge9.trans hBridge8
  have hInt11 : (9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21652395218833298305008891181964079060979977023173273219659885326959851030209601 : Int) * (68214466422622912401 : Int) * (2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601 : Int) = (1477006586624464914735702892209462881847876905445213624830750774156560589014756165872347808092162001 : Int) * 9400849590261208333113399254448431854898178830523614402972680123731665307459741322866521302081 * 311380761249889524907921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E0LogP4 * (q11EdgeS005G020082E0LogY ^ 2)) = N3.frac (1477006586624464914735702892209462881847876905445213624830750774156560589014756165872347808092162001) (2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1477006586624464914735702892209462881847876905445213624830750774156560589014756165872347808092162001 : Int) * 2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601 = (1477006586624464914735702892209462881847876905445213624830750774156560589014756165872347808092162001 : Int) * 2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E0LogP4 * (q11EdgeS005G020082E0LogY ^ 2)) = q11EdgeS005G020082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 4 q11EdgeS005G020082E0LogP4 q11EdgeS005G020082E0LogP5 q11EdgeS005G020082E0LogP4_exact hBridge19
theorem q11EdgeS005G020082E0LogP6_exact : (q11EdgeS005G020082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082E0LogP6 := by
  have hBridge1 : q11EdgeS005G020082E0LogP6 = N3.frac (100753216209287441969122757870568968113476193197134034091557482109754443853718098445821887881121183131244606283323874401) (911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521) := by simp only [q11EdgeS005G020082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082E0LogP5 = N3.frac (1477006586624464914735702892209462881847876905445213624830750774156560589014756165872347808092162001) (2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601) := by simp only [q11EdgeS005G020082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge10 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge9.trans hBridge8
  have hInt11 : (2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1477006586624464914735702892209462881847876905445213624830750774156560589014756165872347808092162001 : Int) * (68214466422622912401 : Int) * (911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521 : Int) = (100753216209287441969122757870568968113476193197134034091557482109754443853718098445821887881121183131244606283323874401 : Int) * 2927243701811247077385588906013072654959560585027550755825625895043357836719038888004329810413093788952176186550683601 * 311380761249889524907921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082E0LogP5 * (q11EdgeS005G020082E0LogY ^ 2)) = N3.frac (100753216209287441969122757870568968113476193197134034091557482109754443853718098445821887881121183131244606283323874401) (911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (100753216209287441969122757870568968113476193197134034091557482109754443853718098445821887881121183131244606283323874401 : Int) * 911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521 = (100753216209287441969122757870568968113476193197134034091557482109754443853718098445821887881121183131244606283323874401 : Int) * 911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082E0LogP5 * (q11EdgeS005G020082E0LogY ^ 2)) = q11EdgeS005G020082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0LogY ^ 2) 5 q11EdgeS005G020082E0LogP5 q11EdgeS005G020082E0LogP6 q11EdgeS005G020082E0LogP5_exact hBridge19
def q11EdgeS005G020082E0LogPositive : QI := ⟨((4068777181 : Rat) / 137438953472), ((16275108725 : Rat) / 549755813888)⟩
theorem q11EdgeS005G020082E0LogPositive_exact : logPos q11EdgeS005G020082E0LogArgument q11EdgeS005G020082E0LogK = q11EdgeS005G020082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082E0LogArgument q11EdgeS005G020082E0LogK q11EdgeS005G020082E0LogDown q11EdgeS005G020082E0LogUp q11EdgeS005G020082E0LogY q11EdgeS005G020082E0LogH0 q11EdgeS005G020082E0LogP6 q11EdgeS005G020082E0LogPositive
    q11EdgeS005G020082E0LogDown_exact q11EdgeS005G020082E0LogUp_exact q11EdgeS005G020082E0LogY_exact q11EdgeS005G020082E0LogH0_exact q11EdgeS005G020082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E0LogDown = N3.frac (283137111895) (274877906944) := by simp only [q11EdgeS005G020082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082E0LogUp = N3.frac (1132548447581) (1099511627776) := by simp only [q11EdgeS005G020082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082E0LogY = N3.frac (8259204951) (558015018839) := by simp only [q11EdgeS005G020082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082E0LogH0 = N3.frac (1127071132838462483224986820556829306569090393413805842344887768293220708868539951352028091396937807576416762914954198732) (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385) := by simp only [q11EdgeS005G020082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082E0LogP6 = N3.frac (100753216209287441969122757870568968113476193197134034091557482109754443853718098445821887881121183131244606283323874401) (911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521) := by simp only [q11EdgeS005G020082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (283137111895 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (558015018839 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 558015018839 ≤ (8259204951 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G020082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8259204951 : Int) * (1127071132838462483224986820556829306569090393413805842344887768293220708868539951352028091396937807576416762914954198732 : Int) * (628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015 : Int) = (9308711480468608024679565595252713185677328200849843004847622505426709298422774774347969556356669246574226639106582910105572322132 : Int) * 558015018839 * 1126988825197330124793451728815032972159430825235607040992865969591692767136829971881666977009041108746587831822013186385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogH0) = N3.frac (9308711480468608024679565595252713185677328200849843004847622505426709298422774774347969556356669246574226639106582910105572322132) (628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (9308711480468608024679565595252713185677328200849843004847622505426709298422774774347969556356669246574226639106582910105572322132 : Int) * (628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015 : Int) = (18617422960937216049359131190505426371354656401699686009695245010853418596845549548695939112713338493148453278213165820211144644264 : Int) * 1 * 628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogH0)) = N3.frac (18617422960937216049359131190505426371354656401699686009695245010853418596845549548695939112713338493148453278213165820211144644264) (628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (508623643188627462513862027187887635476560429084807567742549251422864055630653687225264351749623655198933065800295986676767450114618268032271295299632119 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8259204951 : Int) * (100753216209287441969122757870568968113476193197134034091557482109754443853718098445821887881121183131244606283323874401 : Int) * (508623643188627462513862027187887635476560429084807567742549251422864055630653687225264351749623655198933065800295986676767450114618268032271295299632119 : Int) = (832141462144920292893503870931377438629783704674401933379594343541977828070880038442037541651922975148553135007274252189241359351 : Int) * 558015018839 * 911487372233930731250667062993953273179887127853039732120343965677811682887304809568432827594092660867219389662912116730134643397779129703521 := by decide +kernel
  have hBridge31 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) = N3.frac (832141462144920292893503870931377438629783704674401933379594343541977828070880038442037541651922975148553135007274252189241359351) (508623643188627462513862027187887635476560429084807567742549251422864055630653687225264351749623655198933065800295986676767450114618268032271295299632119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (558015018839 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (8259204951 : Int) * (8259204951 : Int) * (311380761249889524907921 : Int) = (68214466422622912401 : Int) * 558015018839 * 558015018839 := by decide +kernel
  have hBridge36 : (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) = N3.frac (68214466422622912401) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G020082E0LogY ^ 2) = (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogY) := pow_two q11EdgeS005G020082E0LogY
  have hBridge38 : (q11EdgeS005G020082E0LogY ^ 2) = N3.frac (68214466422622912401) (311380761249889524907921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 311380761249889524907921 - (68214466422622912401 : Int) * 1) * (311380761249889524907921 : Int) = (311312546783466901995520 : Int) * 1 * 311380761249889524907921 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2)) = N3.frac (311312546783466901995520) (311380761249889524907921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (508623643188627462513862027187887635476560429084807567742549251422864055630653687225264351749623655198933065800295986676767450114618268032271295299632119 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (311380761249889524907921 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (508512218544758090912868504859917587563031769564249620761980786699988871322798585807689658342832121317978215764972481904676866542813966714831669328609280 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (311312546783466901995520 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (832141462144920292893503870931377438629783704674401933379594343541977828070880038442037541651922975148553135007274252189241359351 : Int) * 311380761249889524907921 * (508512218544758090912868504859917587563031769564249620761980786699988871322798585807689658342832121317978215764972481904676866542813966714831669328609280 : Int) = (832141462144920292893503870931377438629783704674401933379594343541977828070880038442037541651922975148553135007274252189241359351 : Int) * 508623643188627462513862027187887635476560429084807567742549251422864055630653687225264351749623655198933065800295986676767450114618268032271295299632119 * (311312546783466901995520 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) / ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2))) = N3.frac (832141462144920292893503870931377438629783704674401933379594343541977828070880038442037541651922975148553135007274252189241359351) (508512218544758090912868504859917587563031769564249620761980786699988871322798585807689658342832121317978215764972481904676866542813966714831669328609280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (508512218544758090912868504859917587563031769564249620761980786699988871322798585807689658342832121317978215764972481904676866542813966714831669328609280 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (254256109272379045456434252429958793781515884782124810380990393349994435661399292903844829171416060658989107882486240952338433271406983357415834664304640 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (832141462144920292893503870931377438629783704674401933379594343541977828070880038442037541651922975148553135007274252189241359351 : Int) * (254256109272379045456434252429958793781515884782124810380990393349994435661399292903844829171416060658989107882486240952338433271406983357415834664304640 : Int) = (832141462144920292893503870931377438629783704674401933379594343541977828070880038442037541651922975148553135007274252189241359351 : Int) * 1 * 508512218544758090912868504859917587563031769564249620761980786699988871322798585807689658342832121317978215764972481904676866542813966714831669328609280 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) / ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2)))) = N3.frac (832141462144920292893503870931377438629783704674401933379594343541977828070880038442037541651922975148553135007274252189241359351) (254256109272379045456434252429958793781515884782124810380990393349994435661399292903844829171416060658989107882486240952338433271406983357415834664304640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G020082E0LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G020082E0LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G020082E0LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G020082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1132548447581 : Int) * 274877906944 - (283137111895 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G020082E0LogUp - q11EdgeS005G020082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1132548447580 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (283137111895 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1132548447580 : Int) = (1 : Int) * 1099511627776 * (283137111895 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G020082E0LogUp - q11EdgeS005G020082E0LogDown) / q11EdgeS005G020082E0LogDown) = N3.frac (1) (1132548447580) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (254256109272379045456434252429958793781515884782124810380990393349994435661399292903844829171416060658989107882486240952338433271406983357415834664304640 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((18617422960937216049359131190505426371354656401699686009695245010853418596845549548695939112713338493148453278213165820211144644264 : Int) * 254256109272379045456434252429958793781515884782124810380990393349994435661399292903844829171416060658989107882486240952338433271406983357415834664304640 - (832141462144920292893503870931377438629783704674401933379594343541977828070880038442037541651922975148553135007274252189241359351 : Int) * 628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015) * (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Int) = (52689430513766890589301397001540750847201462372805279114741037697082155146908025978730025674569029922474895392499328736757757826844127567369786420681791 : Int) * 628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015 * 254256109272379045456434252429958793781515884782124810380990393349994435661399292903844829171416060658989107882486240952338433271406983357415834664304640 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) / ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2))))) = N3.frac (52689430513766890589301397001540750847201462372805279114741037697082155146908025978730025674569029922474895392499328736757757826844127567369786420681791) (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G020082E0LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((52689430513766890589301397001540750847201462372805279114741037697082155146908025978730025674569029922474895392499328736757757826844127567369786420681791 : Int) * 1 + (0 : Int) * 1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480) * (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Int) = (52689430513766890589301397001540750847201462372805279114741037697082155146908025978730025674569029922474895392499328736757757826844127567369786420681791 : Int) * 1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) / ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2))))) + ((q11EdgeS005G020082E0LogK : Rat) * L2.lo)) = N3.frac (52689430513766890589301397001540750847201462372805279114741037697082155146908025978730025674569029922474895392499328736757757826844127567369786420681791) (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (254256109272379045456434252429958793781515884782124810380990393349994435661399292903844829171416060658989107882486240952338433271406983357415834664304640 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (355958552981330663639007953401942311294122238694974734533386550689992209925959010065382760839982484922584751035480737333273806579969776700382168530026496 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((18617422960937216049359131190505426371354656401699686009695245010853418596845549548695939112713338493148453278213165820211144644264 : Int) * 254256109272379045456434252429958793781515884782124810380990393349994435661399292903844829171416060658989107882486240952338433271406983357415834664304640 + (832141462144920292893503870931377438629783704674401933379594343541977828070880038442037541651922975148553135007274252189241359351 : Int) * 628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015) * (355958552981330663639007953401942311294122238694974734533386550689992209925959010065382760839982484922584751035480737333273806579969776700382168530026496 : Int) = (10537886102753378117862609396402155946260394285399663679776370933789519354795068059907922672832404448602616783616491131681967514146845881380087159942541 : Int) * 628876690523830647479120187438557743105950954455364579593235149286310440591758216850288238454424254170552656651128851895532193307015 * 254256109272379045456434252429958793781515884782124810380990393349994435661399292903844829171416060658989107882486240952338433271406983357415834664304640 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) / ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2))))) = N3.frac (10537886102753378117862609396402155946260394285399663679776370933789519354795068059907922672832404448602616783616491131681967514146845881380087159942541) (355958552981330663639007953401942311294122238694974734533386550689992209925959010065382760839982484922584751035480737333273806579969776700382168530026496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (355958552981330663639007953401942311294122238694974734533386550689992209925959010065382760839982484922584751035480737333273806579969776700382168530026496 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1132548447580 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((10537886102753378117862609396402155946260394285399663679776370933789519354795068059907922672832404448602616783616491131681967514146845881380087159942541 : Int) * 1132548447580 + (1 : Int) * 355958552981330663639007953401942311294122238694974734533386550689992209925959010065382760839982484922584751035480737333273806579969776700382168530026496) * (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Int) = (52689430515338384302195412503212423977354041545426029707894670006320532889770180202285767504386757726553564941018726358955301018224171736365907516007361 : Int) * 355958552981330663639007953401942311294122238694974734533386550689992209925959010065382760839982484922584751035480737333273806579969776700382168530026496 * 1132548447580 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) / ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2))))) + ((q11EdgeS005G020082E0LogUp - q11EdgeS005G020082E0LogDown) / q11EdgeS005G020082E0LogDown)) = N3.frac (52689430515338384302195412503212423977354041545426029707894670006320532889770180202285767504386757726553564941018726358955301018224171736365907516007361) (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G020082E0LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((52689430515338384302195412503212423977354041545426029707894670006320532889770180202285767504386757726553564941018726358955301018224171736365907516007361 : Int) * 1 + (0 : Int) * 1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480) * (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Int) = (52689430515338384302195412503212423977354041545426029707894670006320532889770180202285767504386757726553564941018726358955301018224171736365907516007361 : Int) * 1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) / ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2))))) + ((q11EdgeS005G020082E0LogUp - q11EdgeS005G020082E0LogDown) / q11EdgeS005G020082E0LogDown)) + ((q11EdgeS005G020082E0LogK : Rat) * L2.hi)) = N3.frac (52689430515338384302195412503212423977354041545426029707894670006320532889770180202285767504386757726553564941018726358955301018224171736365907516007361) (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Nat) := by decide +kernel
  have hInt113 : (32550217448 : Int) * 1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 ≤ (52689430513766890589301397001540750847201462372805279114741037697082155146908025978730025674569029922474895392499328736757757826844127567369786420681791 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (52689430513766890589301397001540750847201462372805279114741037697082155146908025978730025674569029922474895392499328736757757826844127567369786420681791 : Int) * 1099511627776 < ((32550217448 : Int)+1) * 1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) / ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2))))) + ((q11EdgeS005G020082E0LogK : Rat) * L2.lo))) = N3.frac (32550217448) 1099511627776 := root129_rdn_cert (32550217448 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 : Nat) := by decide +kernel
  have hInt117 : ((32550217450 : Int)-1) * 1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 < (52689430515338384302195412503212423977354041545426029707894670006320532889770180202285767504386757726553564941018726358955301018224171736365907516007361 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (52689430515338384302195412503212423977354041545426029707894670006320532889770180202285767504386757726553564941018726358955301018224171736365907516007361 : Int) * 1099511627776 ≤ (32550217450 : Int) * 1779792764906653318195039767009711556470611193474873672666932753449961049629795050326913804199912424612923755177403686666369032899848883501910842650132480 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) / ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2))))) + ((q11EdgeS005G020082E0LogUp - q11EdgeS005G020082E0LogDown) / q11EdgeS005G020082E0LogDown)) + ((q11EdgeS005G020082E0LogK : Rat) * L2.hi))) = N3.frac (32550217450) 1099511627776 := root129_rup_cert (32550217450 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G020082E0LogPositive.lo = N3.frac (4068777181) (137438953472) := by simp only [q11EdgeS005G020082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G020082E0LogPositive.hi = N3.frac (16275108725) (549755813888) := by simp only [q11EdgeS005G020082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (32550217448 : Int) * 137438953472 = (4068777181 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) / ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2))))) + ((q11EdgeS005G020082E0LogK : Rat) * L2.lo))) = q11EdgeS005G020082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (32550217450 : Int) * 549755813888 = (16275108725 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082E0LogY * q11EdgeS005G020082E0LogP6) / ((1 : Rat) - (q11EdgeS005G020082E0LogY ^ 2))))) + ((q11EdgeS005G020082E0LogUp - q11EdgeS005G020082E0LogDown) / q11EdgeS005G020082E0LogDown)) + ((q11EdgeS005G020082E0LogK : Rat) * L2.hi))) = q11EdgeS005G020082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G020082E0LogValue : QI := ⟨((4068777181 : Rat) / 137438953472), ((16275108725 : Rat) / 549755813888)⟩
theorem q11EdgeS005G020082E0LogValue_exact : logI q11EdgeS005G020082E0LogArgument = q11EdgeS005G020082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082E0LogArgument q11EdgeS005G020082E0LogK q11EdgeS005G020082E0LogPositive q11EdgeS005G020082E0LogValue q11EdgeS005G020082E0LogK_exact q11EdgeS005G020082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E0LogArgument = N3.frac (572443208583233561980353715380843038624305201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (572443208583233561980353715380843038624305201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082E0LogPositive.lo = N3.frac (4068777181) (137438953472) := by simp only [q11EdgeS005G020082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082E0LogPositive.hi = N3.frac (16275108725) (549755813888) := by simp only [q11EdgeS005G020082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082E0LogValue.lo = N3.frac (4068777181) (137438953472) := by simp only [q11EdgeS005G020082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082E0LogValue.hi = N3.frac (16275108725) (549755813888) := by simp only [q11EdgeS005G020082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4068777181 : Int) * 137438953472 = (4068777181 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082E0LogPositive.lo = q11EdgeS005G020082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16275108725 : Int) * 549755813888 = (16275108725 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082E0LogPositive.hi = q11EdgeS005G020082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082E0AtanMagnitude : Rat := ((9242148974435256772601 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082E0AtanReduced : Rat := ((9242148974435256772601 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082E0AtanRatio : Rat := ((-3584365148779486454798 : Rat) / 53379475169735256772601)
def q11EdgeS005G020082E0AtanDown : Rat := ((-73830833795 : Rat) / 1099511627776)
def q11EdgeS005G020082E0AtanUp : Rat := ((-36915416897 : Rat) / 549755813888)
def q11EdgeS005G020082E0AtanIndex : Nat := 2
theorem q11EdgeS005G020082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082E0AtanArgument = q11EdgeS005G020082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082E0AtanArgument = N3.frac (9242148974435256772601) (22068663097650000000000) := by simp only [q11EdgeS005G020082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 22068663097650000000000 ≤ (9242148974435256772601 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G020082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082E0AtanMagnitude = N3.frac (9242148974435256772601) (22068663097650000000000) := by simp only [q11EdgeS005G020082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9242148974435256772601 : Int) * 22068663097650000000000 = (9242148974435256772601 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082E0AtanArgument = q11EdgeS005G020082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082E0AtanMagnitude = q11EdgeS005G020082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G020082E0AtanMagnitude = N3.frac (9242148974435256772601) (22068663097650000000000) := by simp only [q11EdgeS005G020082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (9242148974435256772601 : Int) * 1 ≤ (1 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082E0AtanReduced = N3.frac (9242148974435256772601) (22068663097650000000000) := by simp only [q11EdgeS005G020082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9242148974435256772601 : Int) * 22068663097650000000000 = (9242148974435256772601 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082E0AtanMagnitude = q11EdgeS005G020082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082E0AtanIndex_exact : atIdx q11EdgeS005G020082E0AtanReduced = q11EdgeS005G020082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G020082E0AtanReduced = N3.frac (9242148974435256772601) (22068663097650000000000) := by simp only [q11EdgeS005G020082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 22068663097650000000000 ≤ (9242148974435256772601 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 22068663097650000000000 ≤ (9242148974435256772601 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (9242148974435256772601 : Int) * 8 < (5 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G020082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G020082E0AtanIndex]
theorem q11EdgeS005G020082E0AtanRatio_exact : (q11EdgeS005G020082E0AtanReduced - (q11EdgeS005G020082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082E0AtanReduced * ((q11EdgeS005G020082E0AtanIndex : Rat) / 4)) = q11EdgeS005G020082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G020082E0AtanReduced = N3.frac (9242148974435256772601) (22068663097650000000000) := by simp only [q11EdgeS005G020082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G020082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G020082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G020082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9242148974435256772601 : Int) * 2 - (1 : Int) * 22068663097650000000000) * (22068663097650000000000 : Int) = (-1792182574389743227399 : Int) * 22068663097650000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082E0AtanReduced - ((q11EdgeS005G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1792182574389743227399) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (44137326195300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9242148974435256772601 : Int) * (1 : Int) * (44137326195300000000000 : Int) = (9242148974435256772601 : Int) * 22068663097650000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082E0AtanReduced * ((q11EdgeS005G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (9242148974435256772601) (44137326195300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (44137326195300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44137326195300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 44137326195300000000000 + (9242148974435256772601 : Int) * 1) * (44137326195300000000000 : Int) = (53379475169735256772601 : Int) * 1 * 44137326195300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082E0AtanReduced * ((q11EdgeS005G020082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (53379475169735256772601) (44137326195300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (44137326195300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (53379475169735256772601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53379475169735256772601 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1792182574389743227399 : Int) * 44137326195300000000000 * (53379475169735256772601 : Int) = (-3584365148779486454798 : Int) * 22068663097650000000000 * (53379475169735256772601 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082E0AtanReduced - ((q11EdgeS005G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082E0AtanReduced * ((q11EdgeS005G020082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3584365148779486454798) (53379475169735256772601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082E0AtanRatio = N3.frac (-3584365148779486454798) (53379475169735256772601) := by simp only [q11EdgeS005G020082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (53379475169735256772601 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (53379475169735256772601 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-3584365148779486454798 : Int) * 53379475169735256772601 = (-3584365148779486454798 : Int) * 53379475169735256772601 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082E0AtanReduced - ((q11EdgeS005G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082E0AtanReduced * ((q11EdgeS005G020082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082E0AtanDown_exact : rdn q11EdgeS005G020082E0AtanRatio = q11EdgeS005G020082E0AtanDown := by
  have hBridge1 : q11EdgeS005G020082E0AtanRatio = N3.frac (-3584365148779486454798) (53379475169735256772601) := by simp only [q11EdgeS005G020082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (53379475169735256772601 : Nat) := by decide +kernel
  have hInt3 : (-73830833795 : Int) * 53379475169735256772601 ≤ (-3584365148779486454798 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3584365148779486454798 : Int) * 1099511627776 < ((-73830833795 : Int)+1) * 53379475169735256772601 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082E0AtanRatio) = N3.frac (-73830833795) 1099511627776 := root129_rdn_cert (-73830833795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-73830833795 : Int) * 1099511627776 = (-73830833795 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082E0AtanRatio) = q11EdgeS005G020082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082E0AtanUp_exact : rup q11EdgeS005G020082E0AtanRatio = q11EdgeS005G020082E0AtanUp := by
  have hBridge1 : q11EdgeS005G020082E0AtanRatio = N3.frac (-3584365148779486454798) (53379475169735256772601) := by simp only [q11EdgeS005G020082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (53379475169735256772601 : Nat) := by decide +kernel
  have hInt3 : ((-73830833794 : Int)-1) * 53379475169735256772601 < (-3584365148779486454798 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3584365148779486454798 : Int) * 1099511627776 ≤ (-73830833794 : Int) * 53379475169735256772601 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082E0AtanRatio) = N3.frac (-73830833794) 1099511627776 := root129_rup_cert (-73830833794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082E0AtanUp = N3.frac (-36915416897) (549755813888) := by simp only [q11EdgeS005G020082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-73830833794 : Int) * 549755813888 = (-36915416897 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082E0AtanRatio) = q11EdgeS005G020082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082E0AtanH0 : Rat := ((1786816828152424247213411713864932617037046633736047862480517550110819928145293515806715178768968356872528543632401189842793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G020082E0AtanH1 : Rat := ((492082423258062527382284493274130732188168792180213780843534070942398230894051377100250597803807391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G020082E0AtanH2 : Rat := ((1220495310819382793864978013082566265463587754090350660003270648865318864893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G020082E0AtanH3 : Rat := ((144183115969993573557472334192064346610314051401199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G020082E0AtanH4 : Rat := ((13249125087591136694849711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G020082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082E0AtanP1 : Rat := ((5450992018864914102025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082E0AtanP2 : Rat := ((29713313989728992057535901676781712109100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082E0AtanP3 : Rat := ((161967037412039933976426918027121950168053798354596085902241265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082E0AtanP4 : Rat := ((882881028252224631923634229744843633202121479550253846712915363401809547442946375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082E0AtanP5 : Rat := ((4812577438610125211104399694619537069437197941579835323116069390103336359374195656643016106222460980478515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082E0AtanP6 : Rat := ((26233321208033143633451898711087909532755818860271186785833846811327725571506736588756014597786124438405854346179457646601806640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082E0AtanH6_exact : hsum (-q11EdgeS005G020082E0AtanDown ^ 2) 6 0 = q11EdgeS005G020082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge8 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (-5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082E0AtanH5_exact : hsum (-q11EdgeS005G020082E0AtanDown ^ 2) 5 1 = q11EdgeS005G020082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge8 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (-5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5450992018864914102025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH6)) = q11EdgeS005G020082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E0AtanDown ^ 2) 5 0 q11EdgeS005G020082E0AtanH6 q11EdgeS005G020082E0AtanH5 q11EdgeS005G020082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a238ac558d724c86 : q11EdgeS005G020082E0AtanH4 = N3.frac (13249125087591136694849711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanH4_exact : hsum (-q11EdgeS005G020082E0AtanDown ^ 2) 4 2 = q11EdgeS005G020082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge8 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (-5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E0AtanH4 = N3.frac (13249125087591136694849711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a238ac558d724c86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5450992018864914102025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5450992018864914102025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH5) = N3.frac (-5450992018864914102025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5450992018864914102025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13249125087591136694849711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH5)) = N3.frac (13249125087591136694849711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13249125087591136694849711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13249125087591136694849711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH5)) = q11EdgeS005G020082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E0AtanDown ^ 2) 4 1 q11EdgeS005G020082E0AtanH5 q11EdgeS005G020082E0AtanH4 q11EdgeS005G020082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cbe9b142c4040fed : q11EdgeS005G020082E0AtanH3 = N3.frac (144183115969993573557472334192064346610314051401199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanH3_exact : hsum (-q11EdgeS005G020082E0AtanDown ^ 2) 3 3 = q11EdgeS005G020082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge8 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (-5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E0AtanH3 = N3.frac (144183115969993573557472334192064346610314051401199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cbe9b142c4040fed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E0AtanH4 = N3.frac (13249125087591136694849711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a238ac558d724c86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5450992018864914102025 : Int) * (13249125087591136694849711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-72220875109402192098923463835381762231895764775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH4) = N3.frac (-72220875109402192098923463835381762231895764775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-72220875109402192098923463835381762231895764775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144183115969993573557472334192064346610314051401199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH4)) = N3.frac (144183115969993573557472334192064346610314051401199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144183115969993573557472334192064346610314051401199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144183115969993573557472334192064346610314051401199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH4)) = q11EdgeS005G020082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E0AtanDown ^ 2) 3 2 q11EdgeS005G020082E0AtanH4 q11EdgeS005G020082E0AtanH3 q11EdgeS005G020082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_48b0840a9d4a4e5e : q11EdgeS005G020082E0AtanH2 = N3.frac (1220495310819382793864978013082566265463587754090350660003270648865318864893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanH2_exact : hsum (-q11EdgeS005G020082E0AtanDown ^ 2) 2 4 = q11EdgeS005G020082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge8 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (-5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E0AtanH2 = N3.frac (1220495310819382793864978013082566265463587754090350660003270648865318864893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48b0840a9d4a4e5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E0AtanH3 = N3.frac (144183115969993573557472334192064346610314051401199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cbe9b142c4040fed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5450992018864914102025 : Int) * (144183115969993573557472334192064346610314051401199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-785941014407509307249430986455253200971717288890655595000489726093327975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH3) = N3.frac (-785941014407509307249430986455253200971717288890655595000489726093327975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-785941014407509307249430986455253200971717288890655595000489726093327975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220495310819382793864978013082566265463587754090350660003270648865318864893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH3)) = N3.frac (1220495310819382793864978013082566265463587754090350660003270648865318864893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220495310819382793864978013082566265463587754090350660003270648865318864893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220495310819382793864978013082566265463587754090350660003270648865318864893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH3)) = q11EdgeS005G020082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E0AtanDown ^ 2) 2 3 q11EdgeS005G020082E0AtanH3 q11EdgeS005G020082E0AtanH2 q11EdgeS005G020082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c39fc67fe42f8020 : q11EdgeS005G020082E0AtanH1 = N3.frac (492082423258062527382284493274130732188168792180213780843534070942398230894051377100250597803807391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanH1_exact : hsum (-q11EdgeS005G020082E0AtanDown ^ 2) 1 5 = q11EdgeS005G020082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge8 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (-5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E0AtanH1 = N3.frac (492082423258062527382284493274130732188168792180213780843534070942398230894051377100250597803807391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c39fc67fe42f8020
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E0AtanH2 = N3.frac (1220495310819382793864978013082566265463587754090350660003270648865318864893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48b0840a9d4a4e5e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5450992018864914102025 : Int) * (1220495310819382793864978013082566265463587754090350660003270648865318864893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1330582039667701650965520851035806285055952484173009014232540464534525761276589955053644278541665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH2) = N3.frac (-1330582039667701650965520851035806285055952484173009014232540464534525761276589955053644278541665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1330582039667701650965520851035806285055952484173009014232540464534525761276589955053644278541665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492082423258062527382284493274130732188168792180213780843534070942398230894051377100250597803807391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH2)) = N3.frac (492082423258062527382284493274130732188168792180213780843534070942398230894051377100250597803807391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492082423258062527382284493274130732188168792180213780843534070942398230894051377100250597803807391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492082423258062527382284493274130732188168792180213780843534070942398230894051377100250597803807391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH2)) = q11EdgeS005G020082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E0AtanDown ^ 2) 1 4 q11EdgeS005G020082E0AtanH2 q11EdgeS005G020082E0AtanH1 q11EdgeS005G020082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2c69d06c2cab3c9c : q11EdgeS005G020082E0AtanH0 = N3.frac (1786816828152424247213411713864932617037046633736047862480517550110819928145293515806715178768968356872528543632401189842793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanH0_exact : hsum (-q11EdgeS005G020082E0AtanDown ^ 2) 0 6 = q11EdgeS005G020082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge8 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (-5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082E0AtanH0 = N3.frac (1786816828152424247213411713864932617037046633736047862480517550110819928145293515806715178768968356872528543632401189842793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c69d06c2cab3c9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082E0AtanH1 = N3.frac (492082423258062527382284493274130732188168792180213780843534070942398230894051377100250597803807391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c39fc67fe42f8020
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5450992018864914102025 : Int) * (492082423258062527382284493274130732188168792180213780843534070942398230894051377100250597803807391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2682337361803405418140272333154611873439480694604031911129383971848873912377432071629051054167160312552354544712823066775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH1) = N3.frac (-2682337361803405418140272333154611873439480694604031911129383971848873912377432071629051054167160312552354544712823066775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2682337361803405418140272333154611873439480694604031911129383971848873912377432071629051054167160312552354544712823066775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786816828152424247213411713864932617037046633736047862480517550110819928145293515806715178768968356872528543632401189842793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH1)) = N3.frac (1786816828152424247213411713864932617037046633736047862480517550110819928145293515806715178768968356872528543632401189842793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786816828152424247213411713864932617037046633736047862480517550110819928145293515806715178768968356872528543632401189842793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786816828152424247213411713864932617037046633736047862480517550110819928145293515806715178768968356872528543632401189842793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082E0AtanDown ^ 2)) * q11EdgeS005G020082E0AtanH1)) = q11EdgeS005G020082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082E0AtanDown ^ 2) 0 5 q11EdgeS005G020082E0AtanH1 q11EdgeS005G020082E0AtanH0 q11EdgeS005G020082E0AtanH1_exact hBridge33
theorem q11EdgeS005G020082E0AtanP0_exact : (q11EdgeS005G020082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G020082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_435f0b127cc71962 : q11EdgeS005G020082E0AtanP1 = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanP1_exact : (q11EdgeS005G020082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G020082E0AtanP1 = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_435f0b127cc71962
  have hBridge2 : q11EdgeS005G020082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge10 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5450992018864914102025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E0AtanP0 * (q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5450992018864914102025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5450992018864914102025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E0AtanP0 * (q11EdgeS005G020082E0AtanDown ^ 2)) = q11EdgeS005G020082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0AtanDown ^ 2) 0 q11EdgeS005G020082E0AtanP0 q11EdgeS005G020082E0AtanP1 q11EdgeS005G020082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8c1e411c6c508267 : q11EdgeS005G020082E0AtanP2 = N3.frac (29713313989728992057535901676781712109100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanP2_exact : (q11EdgeS005G020082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G020082E0AtanP2 = N3.frac (29713313989728992057535901676781712109100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c1e411c6c508267
  have hBridge2 : q11EdgeS005G020082E0AtanP1 = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_435f0b127cc71962
  have hBridge3 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge10 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5450992018864914102025 : Int) * (5450992018864914102025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29713313989728992057535901676781712109100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E0AtanP1 * (q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (29713313989728992057535901676781712109100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29713313989728992057535901676781712109100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29713313989728992057535901676781712109100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E0AtanP1 * (q11EdgeS005G020082E0AtanDown ^ 2)) = q11EdgeS005G020082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0AtanDown ^ 2) 1 q11EdgeS005G020082E0AtanP1 q11EdgeS005G020082E0AtanP2 q11EdgeS005G020082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fa2ed343fb847a55 : q11EdgeS005G020082E0AtanP3 = N3.frac (161967037412039933976426918027121950168053798354596085902241265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanP3_exact : (q11EdgeS005G020082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G020082E0AtanP3 = N3.frac (161967037412039933976426918027121950168053798354596085902241265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa2ed343fb847a55
  have hBridge2 : q11EdgeS005G020082E0AtanP2 = N3.frac (29713313989728992057535901676781712109100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c1e411c6c508267
  have hBridge3 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge10 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29713313989728992057535901676781712109100625 : Int) * (5450992018864914102025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (161967037412039933976426918027121950168053798354596085902241265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E0AtanP2 * (q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (161967037412039933976426918027121950168053798354596085902241265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161967037412039933976426918027121950168053798354596085902241265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (161967037412039933976426918027121950168053798354596085902241265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E0AtanP2 * (q11EdgeS005G020082E0AtanDown ^ 2)) = q11EdgeS005G020082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0AtanDown ^ 2) 2 q11EdgeS005G020082E0AtanP2 q11EdgeS005G020082E0AtanP3 q11EdgeS005G020082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_643ac8996211c799 : q11EdgeS005G020082E0AtanP4 = N3.frac (882881028252224631923634229744843633202121479550253846712915363401809547442946375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanP4_exact : (q11EdgeS005G020082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G020082E0AtanP4 = N3.frac (882881028252224631923634229744843633202121479550253846712915363401809547442946375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_643ac8996211c799
  have hBridge2 : q11EdgeS005G020082E0AtanP3 = N3.frac (161967037412039933976426918027121950168053798354596085902241265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa2ed343fb847a55
  have hBridge3 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge10 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161967037412039933976426918027121950168053798354596085902241265625 : Int) * (5450992018864914102025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (882881028252224631923634229744843633202121479550253846712915363401809547442946375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E0AtanP3 * (q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (882881028252224631923634229744843633202121479550253846712915363401809547442946375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (882881028252224631923634229744843633202121479550253846712915363401809547442946375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (882881028252224631923634229744843633202121479550253846712915363401809547442946375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E0AtanP3 * (q11EdgeS005G020082E0AtanDown ^ 2)) = q11EdgeS005G020082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0AtanDown ^ 2) 3 q11EdgeS005G020082E0AtanP3 q11EdgeS005G020082E0AtanP4 q11EdgeS005G020082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ef207b8f6d18066c : q11EdgeS005G020082E0AtanP5 = N3.frac (4812577438610125211104399694619537069437197941579835323116069390103336359374195656643016106222460980478515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanP5_exact : (q11EdgeS005G020082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G020082E0AtanP5 = N3.frac (4812577438610125211104399694619537069437197941579835323116069390103336359374195656643016106222460980478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef207b8f6d18066c
  have hBridge2 : q11EdgeS005G020082E0AtanP4 = N3.frac (882881028252224631923634229744843633202121479550253846712915363401809547442946375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_643ac8996211c799
  have hBridge3 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge10 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (882881028252224631923634229744843633202121479550253846712915363401809547442946375390625 : Int) * (5450992018864914102025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4812577438610125211104399694619537069437197941579835323116069390103336359374195656643016106222460980478515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E0AtanP4 * (q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (4812577438610125211104399694619537069437197941579835323116069390103336359374195656643016106222460980478515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4812577438610125211104399694619537069437197941579835323116069390103336359374195656643016106222460980478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4812577438610125211104399694619537069437197941579835323116069390103336359374195656643016106222460980478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E0AtanP4 * (q11EdgeS005G020082E0AtanDown ^ 2)) = q11EdgeS005G020082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0AtanDown ^ 2) 4 q11EdgeS005G020082E0AtanP4 q11EdgeS005G020082E0AtanP5 q11EdgeS005G020082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_13541a72b12bba5b : q11EdgeS005G020082E0AtanP6 = N3.frac (26233321208033143633451898711087909532755818860271186785833846811327725571506736588756014597786124438405854346179457646601806640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanP6_exact : (q11EdgeS005G020082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G020082E0AtanP6 = N3.frac (26233321208033143633451898711087909532755818860271186785833846811327725571506736588756014597786124438405854346179457646601806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_13541a72b12bba5b
  have hBridge2 : q11EdgeS005G020082E0AtanP5 = N3.frac (4812577438610125211104399694619537069437197941579835323116069390103336359374195656643016106222460980478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef207b8f6d18066c
  have hBridge3 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73830833795 : Int) * (-73830833795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5450992018864914102025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082E0AtanDown ^ 2) = (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanDown) := pow_two q11EdgeS005G020082E0AtanDown
  have hBridge10 : (q11EdgeS005G020082E0AtanDown ^ 2) = N3.frac (5450992018864914102025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4812577438610125211104399694619537069437197941579835323116069390103336359374195656643016106222460980478515625 : Int) * (5450992018864914102025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26233321208033143633451898711087909532755818860271186785833846811327725571506736588756014597786124438405854346179457646601806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082E0AtanP5 * (q11EdgeS005G020082E0AtanDown ^ 2)) = N3.frac (26233321208033143633451898711087909532755818860271186785833846811327725571506736588756014597786124438405854346179457646601806640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26233321208033143633451898711087909532755818860271186785833846811327725571506736588756014597786124438405854346179457646601806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26233321208033143633451898711087909532755818860271186785833846811327725571506736588756014597786124438405854346179457646601806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082E0AtanP5 * (q11EdgeS005G020082E0AtanDown ^ 2)) = q11EdgeS005G020082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082E0AtanDown ^ 2) 5 q11EdgeS005G020082E0AtanP5 q11EdgeS005G020082E0AtanP6 q11EdgeS005G020082E0AtanP5_exact hBridge19
def q11EdgeS005G020082E0AtanSeries : QI := ⟨((-2073293625808545433900555643910733416418186011323366268147367622011250035071761817715517090595059820175982213451861627460770730506040809081017497147617776916655 : Rat) / (9009 * 2 ^ 520)), ((-2073293625780418916767181360313122623464122666483322274689213656666828075776076727818040317958030047588739922306478827023637053213427699461354762818918897002321 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G020082E0AtanShifted : QI := ⟨((5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G020082E0AtanPositive : QI := ⟨((5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G020082E0AtanValue : QI := ⟨((218032885441 : Rat) / 549755813888), ((109016442721 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ce661c8866582aee : q11EdgeS005G020082E0AtanSeries.lo = N3.frac (-2073293625808545433900555643910733416418186011323366268147367622011250035071761817715517090595059820175982213451861627460770730506040809081017497147617776916655) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_166ba5c03f1d52a1 : q11EdgeS005G020082E0AtanSeries.hi = N3.frac (-2073293625780418916767181360313122623464122666483322274689213656666828075776076727818040317958030047588739922306478827023637053213427699461354762818918897002321) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanSeries_exact : atser q11EdgeS005G020082E0AtanRatio = q11EdgeS005G020082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082E0AtanRatio q11EdgeS005G020082E0AtanDown q11EdgeS005G020082E0AtanUp q11EdgeS005G020082E0AtanH0 q11EdgeS005G020082E0AtanP6 q11EdgeS005G020082E0AtanSeries
    q11EdgeS005G020082E0AtanDown_exact q11EdgeS005G020082E0AtanUp_exact q11EdgeS005G020082E0AtanH0_exact q11EdgeS005G020082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E0AtanDown = N3.frac (-73830833795) (1099511627776) := by simp only [q11EdgeS005G020082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082E0AtanUp = N3.frac (-36915416897) (549755813888) := by simp only [q11EdgeS005G020082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082E0AtanH0 = N3.frac (1786816828152424247213411713864932617037046633736047862480517550110819928145293515806715178768968356872528543632401189842793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c69d06c2cab3c9c
  have hBridge7 : q11EdgeS005G020082E0AtanP6 = N3.frac (26233321208033143633451898711087909532755818860271186785833846811327725571506736588756014597786124438405854346179457646601806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_13541a72b12bba5b
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-73830833795 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-73830833795 : Int) * (1786816828152424247213411713864932617037046633736047862480517550110819928145293515806715178768968356872528543632401189842793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-131922176261430711522341392141267937127336575373030389634964107667812529946069008177016793708595415459869900906317217824043492161589435 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanH0) = N3.frac (-131922176261430711522341392141267937127336575373030389634964107667812529946069008177016793708595415459869900906317217824043492161589435) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G020082E0AtanDown) = N3.frac (73830833795) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-73830833795) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (73830833795 : Int) * (26233321208033143633451898711087909532755818860271186785833846811327725571506736588756014597786124438405854346179457646601806640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1936827978001143646452749535865506172346890970591808320212299004412628029945285256807290579575741128369130346987753930749499832630711669921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G020082E0AtanDown) * q11EdgeS005G020082E0AtanP6) = N3.frac (1936827978001143646452749535865506172346890970591808320212299004412628029945285256807290579575741128369130346987753930749499832630711669921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1936827978001143646452749535865506172346890970591808320212299004412628029945285256807290579575741128369130346987753930749499832630711669921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1936827978001143646452749535865506172346890970591808320212299004412628029945285256807290579575741128369130346987753930749499832630711669921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G020082E0AtanDown) * q11EdgeS005G020082E0AtanP6) / (13 : Rat)) = N3.frac (1936827978001143646452749535865506172346890970591808320212299004412628029945285256807290579575741128369130346987753930749499832630711669921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-131922176261430711522341392141267937127336575373030389634964107667812529946069008177016793708595415459869900906317217824043492161589435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1936827978001143646452749535865506172346890970591808320212299004412628029945285256807290579575741128369130346987753930749499832630711669921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2073293625808545433900555643910733416418186011323366268147367622011250035071761817715517090595059820175982213451861627460770730506040809081017497147617776916655 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanH0) - (((-q11EdgeS005G020082E0AtanDown) * q11EdgeS005G020082E0AtanP6) / (13 : Rat))) = N3.frac (-2073293625808545433900555643910733416418186011323366268147367622011250035071761817715517090595059820175982213451861627460770730506040809081017497147617776916655) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-131922176261430711522341392141267937127336575373030389634964107667812529946069008177016793708595415459869900906317217824043492161589435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1936827978001143646452749535865506172346890970591808320212299004412628029945285256807290579575741128369130346987753930749499832630711669921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2073293625808542749456978134325639432907329301731811395356482381764918220825341701813067586429693885271238921474657707846109805479092790274249470981243265197905 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanH0) + (((-q11EdgeS005G020082E0AtanDown) * q11EdgeS005G020082E0AtanP6) / (13 : Rat))) = N3.frac (-2073293625808542749456978134325639432907329301731811395356482381764918220825341701813067586429693885271238921474657707846109805479092790274249470981243265197905) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-36915416897 : Int) * 1099511627776 - (-73830833795 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G020082E0AtanUp - q11EdgeS005G020082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2073293625808542749456978134325639432907329301731811395356482381764918220825341701813067586429693885271238921474657707846109805479092790274249470981243265197905 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2073293625780418916767181360313122623464122666483322274689213656666828075776076727818040317958030047588739922306478827023637053213427699461354762818918897002321 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanH0) + (((-q11EdgeS005G020082E0AtanDown) * q11EdgeS005G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G020082E0AtanUp - q11EdgeS005G020082E0AtanDown)) = N3.frac (-2073293625780418916767181360313122623464122666483322274689213656666828075776076727818040317958030047588739922306478827023637053213427699461354762818918897002321) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G020082E0AtanSeries.lo = N3.frac (-2073293625808545433900555643910733416418186011323366268147367622011250035071761817715517090595059820175982213451861627460770730506040809081017497147617776916655) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce661c8866582aee
  have hBridge53 : q11EdgeS005G020082E0AtanSeries.hi = N3.frac (-2073293625780418916767181360313122623464122666483322274689213656666828075776076727818040317958030047588739922306478827023637053213427699461354762818918897002321) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_166ba5c03f1d52a1
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2073293625808545433900555643910733416418186011323366268147367622011250035071761817715517090595059820175982213451861627460770730506040809081017497147617776916655 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2073293625808545433900555643910733416418186011323366268147367622011250035071761817715517090595059820175982213451861627460770730506040809081017497147617776916655 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanH0) - (((-q11EdgeS005G020082E0AtanDown) * q11EdgeS005G020082E0AtanP6) / (13 : Rat))) = q11EdgeS005G020082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2073293625780418916767181360313122623464122666483322274689213656666828075776076727818040317958030047588739922306478827023637053213427699461354762818918897002321 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2073293625780418916767181360313122623464122666483322274689213656666828075776076727818040317958030047588739922306478827023637053213427699461354762818918897002321 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G020082E0AtanDown * q11EdgeS005G020082E0AtanH0) + (((-q11EdgeS005G020082E0AtanDown) * q11EdgeS005G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G020082E0AtanUp - q11EdgeS005G020082E0AtanDown)) = q11EdgeS005G020082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8e5b1dcae9de6244 : q11EdgeS005G020082E0AtanShifted.lo = N3.frac (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6858b8411a947e3c : q11EdgeS005G020082E0AtanShifted.hi = N3.frac (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanShifted_exact : atanS q11EdgeS005G020082E0AtanReduced = q11EdgeS005G020082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082E0AtanReduced q11EdgeS005G020082E0AtanRatio q11EdgeS005G020082E0AtanIndex q11EdgeS005G020082E0AtanSeries q11EdgeS005G020082E0AtanShifted
    q11EdgeS005G020082E0AtanIndex_exact q11EdgeS005G020082E0AtanRatio_exact q11EdgeS005G020082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082E0AtanSeries.lo = N3.frac (-2073293625808545433900555643910733416418186011323366268147367622011250035071761817715517090595059820175982213451861627460770730506040809081017497147617776916655) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce661c8866582aee
  have hBridge9 : q11EdgeS005G020082E0AtanSeries.hi = N3.frac (-2073293625780418916767181360313122623464122666483322274689213656666828075776076727818040317958030047588739922306478827023637053213427699461354762818918897002321) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_166ba5c03f1d52a1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2073293625808545433900555643910733416418186011323366268147367622011250035071761817715517090595059820175982213451861627460770730506040809081017497147617776916655 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G020082E0AtanSeries.lo) = N3.frac (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2073293625780418916767181360313122623464122666483322274689213656666828075776076727818040317958030047588739922306478827023637053213427699461354762818918897002321 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G020082E0AtanSeries.hi) = N3.frac (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082E0AtanShifted.lo = N3.frac (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e5b1dcae9de6244
  have hBridge21 : q11EdgeS005G020082E0AtanShifted.hi = N3.frac (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6858b8411a947e3c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G020082E0AtanSeries.lo) = q11EdgeS005G020082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G020082E0AtanSeries.hi) = q11EdgeS005G020082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3d091a88cf74bc04 : q11EdgeS005G020082E0AtanPositive.lo = N3.frac (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09359d7e9e9ebaea : q11EdgeS005G020082E0AtanPositive.hi = N3.frac (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082E0AtanPositive_exact : atanP q11EdgeS005G020082E0AtanMagnitude = q11EdgeS005G020082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082E0AtanMagnitude q11EdgeS005G020082E0AtanReduced q11EdgeS005G020082E0AtanShifted q11EdgeS005G020082E0AtanPositive
    q11EdgeS005G020082E0AtanReduced_exact q11EdgeS005G020082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E0AtanMagnitude = N3.frac (9242148974435256772601) (22068663097650000000000) := by simp only [q11EdgeS005G020082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (9242148974435256772601 : Int) * 1 ≤ (1 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082E0AtanShifted.lo = N3.frac (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e5b1dcae9de6244
  have hBridge10 : q11EdgeS005G020082E0AtanShifted.hi = N3.frac (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6858b8411a947e3c
  have hBridge11 : q11EdgeS005G020082E0AtanPositive.lo = N3.frac (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d091a88cf74bc04
  have hBridge12 : q11EdgeS005G020082E0AtanPositive.hi = N3.frac (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09359d7e9e9ebaea
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G020082E0AtanShifted.lo = q11EdgeS005G020082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G020082E0AtanShifted.hi = q11EdgeS005G020082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G020082E0AtanValue_exact : atanI q11EdgeS005G020082E0AtanArgument = q11EdgeS005G020082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082E0AtanArgument q11EdgeS005G020082E0AtanMagnitude q11EdgeS005G020082E0AtanPositive q11EdgeS005G020082E0AtanValue
    q11EdgeS005G020082E0AtanMagnitude_exact q11EdgeS005G020082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E0AtanArgument = N3.frac (9242148974435256772601) (22068663097650000000000) := by simp only [q11EdgeS005G020082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 22068663097650000000000 ≤ (9242148974435256772601 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G020082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082E0AtanPositive.lo = N3.frac (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d091a88cf74bc04
  have hBridge10 : q11EdgeS005G020082E0AtanPositive.hi = N3.frac (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09359d7e9e9ebaea
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (436065770882 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14465434260261237696540641412250187368578091338603689672387582942780423906359656999992401553842528552329180032643844231433631809480670162215297172869623148324392176848667148288 rfl
  have hInt13 : (5847854987173181754085652921607296217350148793997530562822745639006768815508729337531113450281280701108937491113562566073022983634965941033858143258327444955842147912630382213 : Int) * 1099511627776 < ((436065770882 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 279553733006933356933771577109733012581772757797295671839903024808610779545199532479288577039506723556989036008750108427387322630270590793421179656721043675607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS005G020082E0AtanPositive.lo) = N3.frac (436065770882) 1099511627776 := root129_rdn_cert (436065770882 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((436065770884 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2893368339605577758381251664857257298642483342202834209233836789889883282817424109110310104532454926583489946480129257104222118261891674497807286245786846726031576263406125055 rfl
  have hInt17 : (1169570997437318704520085521746850357172345977842237028512019233607124396657377738782065170897572793881038554993680218224067802877742016631672727887547638071100426854105564031 : Int) * 1099511627776 ≤ (436065770884 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 55629259048056452313630933014726777589489477077362859611660403627923654363547197384027921643952128593743867250389610867981708160296476103936384259481991673968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS005G020082E0AtanPositive.hi) = N3.frac (436065770884) 1099511627776 := root129_rup_cert (436065770884 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G020082E0AtanValue.lo = N3.frac (218032885441) (549755813888) := by simp only [q11EdgeS005G020082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G020082E0AtanValue.hi = N3.frac (109016442721) (274877906944) := by simp only [q11EdgeS005G020082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (436065770882 : Int) * 549755813888 = (218032885441 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G020082E0AtanPositive.lo) = q11EdgeS005G020082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (436065770884 : Int) * 274877906944 = (109016442721 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G020082E0AtanPositive.hi) = q11EdgeS005G020082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G020082E0 : EV := ⟨⟨((-16460538205 : Rat) / 1099511627776), ((-16460538201 : Rat) / 1099511627776)⟩, ⟨((4068777181 : Rat) / 274877906944), ((16275108725 : Rat) / 1099511627776)⟩, ⟨((218032885441 : Rat) / 549755813888), ((109016442721 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G020082E0AtU_exact : edge q11EdgeS005G020082E0U q11EdgeS005G020082Y = q11EdgeS005G020082E0 := by
  refine q11Edge082_exact q11EdgeS005G020082E0U q11EdgeS005G020082Y q11EdgeS005G020082E0LogArgument q11EdgeS005G020082E0AtanArgument q11EdgeS005G020082E0LogValue q11EdgeS005G020082E0AtanValue q11EdgeS005G020082E0
    q11EdgeS005G020082E0LogArgument_exact q11EdgeS005G020082E0AtanArgument_exact q11EdgeS005G020082E0LogValue_exact q11EdgeS005G020082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082E0U = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (23574241182188703245000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 23574241182188703245000 ≤ (9242148974435256772601 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G020082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082E0LogValue.lo = N3.frac (4068777181) (137438953472) := by simp only [q11EdgeS005G020082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082E0LogValue.hi = N3.frac (16275108725) (549755813888) := by simp only [q11EdgeS005G020082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (4068777181 : Int) * (274877906944 : Int) = (4068777181 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.lo) = N3.frac (4068777181) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (16275108725 : Int) * (1099511627776 : Int) = (16275108725 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.hi) = N3.frac (16275108725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082E0AtanValue.lo = N3.frac (218032885441) (549755813888) := by simp only [q11EdgeS005G020082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082E0AtanValue.hi = N3.frac (109016442721) (274877906944) := by simp only [q11EdgeS005G020082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((4068777181 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-270809129763 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.lo) - (1 : Rat)) = N3.frac (-270809129763) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9242148974435256772601 : Int) * (-270809129763 : Int) * (6480038073953078920827140833280000 : Int) = (-2502858320906814820973528792023563 : Int) * 23574241182188703245000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.lo) - (1 : Rat))) = N3.frac (-2502858320906814820973528792023563) (6480038073953078920827140833280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (218032885441 : Int) * (20250118981103371627584815104 : Int) = (7518272332821791634865078125 : Int) * 4714848236437740649 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082E0AtanValue.lo) = N3.frac (7518272332821791634865078125) (20250118981103371627584815104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20250118981103371627584815104 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2502858320906814820973528792023563 : Int) * 20250118981103371627584815104 + (7518272332821791634865078125 : Int) * 6480038073953078920827140833280000) * (6480038073953078920827140833280000 : Int) = (-97011174403841497816703792023563 : Int) * 6480038073953078920827140833280000 * 20250118981103371627584815104 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E0AtanValue.lo)) = N3.frac (-97011174403841497816703792023563) (6480038073953078920827140833280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((16275108725 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1083236519051 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1083236519051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (9242148974435256772601 : Int) * (-1083236519051 : Int) * (25920152295812315683308563333120000 : Int) = (-10011433283618017134919679911321651 : Int) * 23574241182188703245000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.hi) - (1 : Rat))) = N3.frac (-10011433283618017134919679911321651) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (10125059490551685813792407552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (109016442721 : Int) * (10125059490551685813792407552 : Int) = (3759136166428136960477578125 : Int) * 4714848236437740649 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082E0AtanValue.hi) = N3.frac (3759136166428136960477578125) (10125059490551685813792407552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (10125059490551685813792407552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25920152295812315683308563333120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-10011433283618017134919679911321651 : Int) * 10125059490551685813792407552 + (3759136166428136960477578125 : Int) * 25920152295812315683308563333120000) * (25920152295812315683308563333120000 : Int) = (-388044697561986516097079911321651 : Int) * 25920152295812315683308563333120000 * 10125059490551685813792407552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E0AtanValue.hi)) = N3.frac (-388044697561986516097079911321651) (25920152295812315683308563333120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6480038073953078920827140833280000 : Nat) := by decide +kernel
  have hInt79 : (-16460538205 : Int) * 6480038073953078920827140833280000 ≤ (-97011174403841497816703792023563 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-97011174403841497816703792023563 : Int) * 1099511627776 < ((-16460538205 : Int)+1) * 6480038073953078920827140833280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E0AtanValue.lo))) = N3.frac (-16460538205) 1099511627776 := root129_rdn_cert (-16460538205 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25920152295812315683308563333120000 : Nat) := by decide +kernel
  have hInt83 : ((-16460538201 : Int)-1) * 25920152295812315683308563333120000 < (-388044697561986516097079911321651 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-388044697561986516097079911321651 : Int) * 1099511627776 ≤ (-16460538201 : Int) * 25920152295812315683308563333120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E0AtanValue.hi))) = N3.frac (-16460538201) 1099511627776 := root129_rup_cert (-16460538201 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082E0.g.lo = N3.frac (-16460538205) (1099511627776) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-16460538205 : Int) * 1099511627776 = (-16460538205 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E0AtanValue.lo))) = q11EdgeS005G020082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082E0.g.hi = N3.frac (-16460538201) (1099511627776) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-16460538201 : Int) * 1099511627776 = (-16460538201 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082E0AtanValue.hi))) = q11EdgeS005G020082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082E0.l.lo = N3.frac (4068777181) (274877906944) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4068777181 : Int) * 274877906944 = (4068777181 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.lo) = q11EdgeS005G020082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082E0.l.hi = N3.frac (16275108725) (1099511627776) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (16275108725 : Int) * 1099511627776 = (16275108725 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082E0LogValue.hi) = q11EdgeS005G020082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082E0.a.lo = N3.frac (218032885441) (549755813888) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (218032885441 : Int) * 549755813888 = (218032885441 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082E0AtanValue.lo = q11EdgeS005G020082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082E0.a.hi = N3.frac (109016442721) (274877906944) := by simp only [q11EdgeS005G020082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (109016442721 : Int) * 274877906944 = (109016442721 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082E0AtanValue.hi = q11EdgeS005G020082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082E0_exact : edge (q11EdgeS005G020082X) q11EdgeS005G020082Y = q11EdgeS005G020082E0 := by
  rw [q11EdgeS005G020082E0U_exact]
  exact q11EdgeS005G020082E0AtU_exact

end Li2Lean.P0.Q11Data
end
