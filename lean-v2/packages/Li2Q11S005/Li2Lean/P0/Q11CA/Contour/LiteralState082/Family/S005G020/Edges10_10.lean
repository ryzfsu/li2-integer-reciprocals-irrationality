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

def q11EdgeS005G020082F01U : Rat := ((44603510747718311640101 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082F01LogArgument : Rat := ((2476499061939401833362918770943198588551290201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082F01AtanArgument : Rat := ((44603510747718311640101 : Rat) / 22068663097650000000000)
theorem q11EdgeS005G020082F01U_exact : q11EdgeS005G020082X + frequencyEdge 1 = q11EdgeS005G020082F01U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 2 + (3 : Int) * 23574241182188703245000) * (23574241182188703245000 : Int) = (44603510747718311640101 : Int) * 23574241182188703245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X + frequencyEdge 1) = N3.frac (44603510747718311640101) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082F01U = N3.frac (44603510747718311640101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (44603510747718311640101 : Int) * 23574241182188703245000 = (44603510747718311640101 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X + frequencyEdge 1) = q11EdgeS005G020082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082F01LogArgument_exact : q11EdgeS005G020082F01U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082F01LogArgument := by
  have hBridge1 : q11EdgeS005G020082F01U = N3.frac (44603510747718311640101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (44603510747718311640101 : Int) * (44603510747718311640101 : Int) * (555744847316001828742947680094673530025000000 : Int) = (1989473171021822939927396270943198588551290201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F01U * q11EdgeS005G020082F01U) = N3.frac (1989473171021822939927396270943198588551290201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01U ^ 2) = (q11EdgeS005G020082F01U * q11EdgeS005G020082F01U) := pow_two q11EdgeS005G020082F01U
  have hBridge8 : (q11EdgeS005G020082F01U ^ 2) = N3.frac (1989473171021822939927396270943198588551290201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1989473171021822939927396270943198588551290201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (2476499061939401833362918770943198588551290201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082F01U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (2476499061939401833362918770943198588551290201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082F01LogArgument = N3.frac (2476499061939401833362918770943198588551290201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2476499061939401833362918770943198588551290201 : Int) * 555744847316001828742947680094673530025000000 = (2476499061939401833362918770943198588551290201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082F01U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082F01AtanArgument_exact : q11EdgeS005G020082F01U / q11EdgeS005G020082Y = q11EdgeS005G020082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G020082F01U = N3.frac (44603510747718311640101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (44603510747718311640101 : Int) * 4714848236437740649 * (22068663097650000000000 : Int) = (44603510747718311640101 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F01U / q11EdgeS005G020082Y) = N3.frac (44603510747718311640101) (22068663097650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082F01AtanArgument = N3.frac (44603510747718311640101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (44603510747718311640101 : Int) * 22068663097650000000000 = (44603510747718311640101 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082F01U / q11EdgeS005G020082Y) = q11EdgeS005G020082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082F01LogK : Int := 2
def q11EdgeS005G020082F01LogDown : Rat := ((612452712771 : Rat) / 549755813888)
def q11EdgeS005G020082F01LogUp : Rat := ((1224905425543 : Rat) / 1099511627776)
def q11EdgeS005G020082F01LogY : Rat := ((62696898883 : Rat) / 1162208526659)
theorem q11EdgeS005G020082F01LogK_exact : logRed q11EdgeS005G020082F01LogArgument = q11EdgeS005G020082F01LogK := by
  have hBridge1 : q11EdgeS005G020082F01LogArgument = N3.frac (2476499061939401833362918770943198588551290201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (244145003187895122849188676760263702956749801 : Int) * 2476499061939401833362918770943198588551290201 + (-1087954075133726007490988053957333425140230404 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082F01LogArgument.num = (2476499061939401833362918770943198588551290201 : Int) ∧ q11EdgeS005G020082F01LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (244145003187895122849188676760263702956749801) (-1087954075133726007490988053957333425140230404) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 2476499061939401833362918770943198588551290201 := by decide +kernel
  have hInt6 : (2476499061939401833362918770943198588551290201 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2476499061939401833362918770943198588551290201 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 555744847316001828742947680094673530025000000 := by decide +kernel
  have hInt9 : (555744847316001828742947680094673530025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 555744847316001828742947680094673530025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2222979389264007314971790720378694120100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2476499061939401833362918770943198588551290201 : Int) * 1 * (2222979389264007314971790720378694120100000000 : Int) = (2476499061939401833362918770943198588551290201 : Int) * 555744847316001828742947680094673530025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F01LogArgument / pow2z (2 : Int)) = N3.frac (2476499061939401833362918770943198588551290201) (2222979389264007314971790720378694120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2222979389264007314971790720378694120100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2476499061939401833362918770943198588551290201 : Int) * 3 ≤ (4 : Int) * 2222979389264007314971790720378694120100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082F01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2222979389264007314971790720378694120100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2222979389264007314971790720378694120100000000 ≤ (2476499061939401833362918770943198588551290201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 148 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2476499061939401833362918770943198588551290201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082F01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G020082F01LogDown_exact : rdn (q11EdgeS005G020082F01LogArgument / pow2z q11EdgeS005G020082F01LogK) = q11EdgeS005G020082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G020082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F01LogArgument = N3.frac (2476499061939401833362918770943198588551290201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2222979389264007314971790720378694120100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2476499061939401833362918770943198588551290201 : Int) * 1 * (2222979389264007314971790720378694120100000000 : Int) = (2476499061939401833362918770943198588551290201 : Int) * 555744847316001828742947680094673530025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F01LogArgument / pow2z q11EdgeS005G020082F01LogK) = N3.frac (2476499061939401833362918770943198588551290201) (2222979389264007314971790720378694120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2222979389264007314971790720378694120100000000 : Nat) := by decide +kernel
  have hInt17 : (1224905425542 : Int) * 2222979389264007314971790720378694120100000000 ≤ (2476499061939401833362918770943198588551290201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2476499061939401833362918770943198588551290201 : Int) * 1099511627776 < ((1224905425542 : Int)+1) * 2222979389264007314971790720378694120100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082F01LogArgument / pow2z q11EdgeS005G020082F01LogK)) = N3.frac (1224905425542) 1099511627776 := root129_rdn_cert (1224905425542 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082F01LogDown = N3.frac (612452712771) (549755813888) := by simp only [q11EdgeS005G020082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1224905425542 : Int) * 549755813888 = (612452712771 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082F01LogArgument / pow2z q11EdgeS005G020082F01LogK)) = q11EdgeS005G020082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082F01LogUp_exact : rup (q11EdgeS005G020082F01LogArgument / pow2z q11EdgeS005G020082F01LogK) = q11EdgeS005G020082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G020082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F01LogArgument = N3.frac (2476499061939401833362918770943198588551290201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2222979389264007314971790720378694120100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2476499061939401833362918770943198588551290201 : Int) * 1 * (2222979389264007314971790720378694120100000000 : Int) = (2476499061939401833362918770943198588551290201 : Int) * 555744847316001828742947680094673530025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F01LogArgument / pow2z q11EdgeS005G020082F01LogK) = N3.frac (2476499061939401833362918770943198588551290201) (2222979389264007314971790720378694120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2222979389264007314971790720378694120100000000 : Nat) := by decide +kernel
  have hInt17 : ((1224905425543 : Int)-1) * 2222979389264007314971790720378694120100000000 < (2476499061939401833362918770943198588551290201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2476499061939401833362918770943198588551290201 : Int) * 1099511627776 ≤ (1224905425543 : Int) * 2222979389264007314971790720378694120100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082F01LogArgument / pow2z q11EdgeS005G020082F01LogK)) = N3.frac (1224905425543) 1099511627776 := root129_rup_cert (1224905425543 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082F01LogUp = N3.frac (1224905425543) (1099511627776) := by simp only [q11EdgeS005G020082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1224905425543 : Int) * 1099511627776 = (1224905425543 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082F01LogArgument / pow2z q11EdgeS005G020082F01LogK)) = q11EdgeS005G020082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082F01LogY_exact : logCoordinate q11EdgeS005G020082F01LogDown = q11EdgeS005G020082F01LogY := by
  have hBridge1 : q11EdgeS005G020082F01LogDown = N3.frac (612452712771) (549755813888) := by simp only [q11EdgeS005G020082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((612452712771 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (62696898883 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082F01LogDown - (1 : Rat)) = N3.frac (62696898883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((612452712771 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1162208526659 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082F01LogDown + (1 : Rat)) = N3.frac (1162208526659) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62696898883 : Int) * 549755813888 * (1162208526659 : Int) = (62696898883 : Int) * 549755813888 * (1162208526659 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082F01LogDown - (1 : Rat)) / (q11EdgeS005G020082F01LogDown + (1 : Rat))) = N3.frac (62696898883) (1162208526659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082F01LogDown = ((q11EdgeS005G020082F01LogDown - (1 : Rat)) / (q11EdgeS005G020082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082F01LogDown = N3.frac (62696898883) (1162208526659) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62696898883 : Int) * 1162208526659 = (62696898883 : Int) * 1162208526659 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082F01LogDown = q11EdgeS005G020082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082F01LogH0 : Rat := ((15594291227247387732514762950801523518525815283321137715885735155093535739109464428453822870722511841935618120153010418360908 : Rat) / 15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465)
def q11EdgeS005G020082F01LogH1 : Rat := ((3851356237891630027740918211612121823524209564891799745142921849699703473350373372708609278840827587 : Rat) / 11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265)
def q11EdgeS005G020082F01LogH2 : Rat := ((1711360336771354773315049245242507625889671394886407161993469354163346337888 : Rat) / 8539011198313990244959789764221854327773726455249288456923283536335412252065)
def q11EdgeS005G020082F01LogH3 : Rat := ((181032134429107749774933240802244676651321731511455 : Rat) / 1264356262620687409196006920404018664075696689851973)
def q11EdgeS005G020082F01LogH4 : Rat := ((14893393363993624790554292 : Rat) / 133722137284449467856525819)
def q11EdgeS005G020082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082F01LogP1 : Rat := ((3930901129545126647689 : Rat) / 1350728659438883513702281)
def q11EdgeS005G020082F01LogP2 : Rat := ((15451983690259152550994513743782647129040721 : Rat) / 1824467911429563361033199019342018274279504602961)
def q11EdgeS005G020082F01LogP3 : Rat := ((60740220141752577134503639302014916230333650361578397437101543769 : Rat) / 2464361096194513779209174535128962287957785412770357419025478654065054041)
def q11EdgeS005G020082F01LogP4 : Rat := ((238763799964034858082445399341507568732336789360735720503090619410853088988481676199841 : Rat) / 3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521)
def q11EdgeS005G020082F01LogP5 : Rat := ((938556890973111292895520696305212285814404693120830741311770548471957576281180985553728832601311901164817449 : Rat) / 4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401)
def q11EdgeS005G020082F01LogP6 : Rat := ((3689374342868565461527234408283468902193493514395075454028493051403429502929477072548071048145142295079613935498476151243022725361 : Rat) / 6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681)
theorem q11EdgeS005G020082F01LogH6_exact : hsum (q11EdgeS005G020082F01LogY ^ 2) 6 0 = q11EdgeS005G020082F01LogH6 := by
  have hBridge1 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge8 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082F01LogH5_exact : hsum (q11EdgeS005G020082F01LogY ^ 2) 5 1 = q11EdgeS005G020082F01LogH5 := by
  have hBridge1 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge8 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3930901129545126647689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1350728659438883513702281 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH6)) = q11EdgeS005G020082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 5 0 q11EdgeS005G020082F01LogH6 q11EdgeS005G020082F01LogH5 q11EdgeS005G020082F01LogH6_exact hBridge32
theorem q11EdgeS005G020082F01LogH4_exact : hsum (q11EdgeS005G020082F01LogY ^ 2) 4 2 = q11EdgeS005G020082F01LogH4 := by
  have hBridge1 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge8 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F01LogH4 = N3.frac (14893393363993624790554292) (133722137284449467856525819) := by simp only [q11EdgeS005G020082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14858015253827718650725091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3930901129545126647689 : Int) * (1 : Int) * (14858015253827718650725091 : Int) = (3930901129545126647689 : Int) * 1350728659438883513702281 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH5) = N3.frac (3930901129545126647689) (14858015253827718650725091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14858015253827718650725091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (133722137284449467856525819 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14858015253827718650725091 + (3930901129545126647689 : Int) * 9) * (133722137284449467856525819 : Int) = (14893393363993624790554292 : Int) * 9 * 14858015253827718650725091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH5)) = N3.frac (14893393363993624790554292) (133722137284449467856525819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133722137284449467856525819 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (133722137284449467856525819 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14893393363993624790554292 : Int) * 133722137284449467856525819 = (14893393363993624790554292 : Int) * 133722137284449467856525819 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH5)) = q11EdgeS005G020082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 4 1 q11EdgeS005G020082F01LogH5 q11EdgeS005G020082F01LogH4 q11EdgeS005G020082F01LogH5_exact hBridge32
theorem q11EdgeS005G020082F01LogH3_exact : hsum (q11EdgeS005G020082F01LogY ^ 2) 3 3 = q11EdgeS005G020082F01LogH3 := by
  have hBridge1 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge8 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F01LogH3 = N3.frac (181032134429107749774933240802244676651321731511455) (1264356262620687409196006920404018664075696689851973) := by simp only [q11EdgeS005G020082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F01LogH4 = N3.frac (14893393363993624790554292) (133722137284449467856525819) := by simp only [q11EdgeS005G020082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (133722137284449467856525819 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (180622323231526772742286702914859809153670955693139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3930901129545126647689 : Int) * (14893393363993624790554292 : Int) * (180622323231526772742286702914859809153670955693139 : Int) = (58544456797282433235219698197838213950110831188 : Int) * 1350728659438883513702281 * 133722137284449467856525819 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH4) = N3.frac (58544456797282433235219698197838213950110831188) (180622323231526772742286702914859809153670955693139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180622323231526772742286702914859809153670955693139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1264356262620687409196006920404018664075696689851973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 180622323231526772742286702914859809153670955693139 + (58544456797282433235219698197838213950110831188 : Int) * 7) * (1264356262620687409196006920404018664075696689851973 : Int) = (181032134429107749774933240802244676651321731511455 : Int) * 7 * 180622323231526772742286702914859809153670955693139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH4)) = N3.frac (181032134429107749774933240802244676651321731511455) (1264356262620687409196006920404018664075696689851973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1264356262620687409196006920404018664075696689851973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1264356262620687409196006920404018664075696689851973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (181032134429107749774933240802244676651321731511455 : Int) * 1264356262620687409196006920404018664075696689851973 = (181032134429107749774933240802244676651321731511455 : Int) * 1264356262620687409196006920404018664075696689851973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH4)) = q11EdgeS005G020082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 3 2 q11EdgeS005G020082F01LogH4 q11EdgeS005G020082F01LogH3 q11EdgeS005G020082F01LogH4_exact hBridge32
theorem q11EdgeS005G020082F01LogH2_exact : hsum (q11EdgeS005G020082F01LogY ^ 2) 2 4 = q11EdgeS005G020082F01LogH2 := by
  have hBridge1 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge8 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F01LogH2 = N3.frac (1711360336771354773315049245242507625889671394886407161993469354163346337888) (8539011198313990244959789764221854327773726455249288456923283536335412252065) := by simp only [q11EdgeS005G020082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F01LogH3 = N3.frac (181032134429107749774933240802244676651321731511455) (1264356262620687409196006920404018664075696689851973) := by simp only [q11EdgeS005G020082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1264356262620687409196006920404018664075696689851973 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1707802239662798048991957952844370865554745291049857691384656707267082450413 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3930901129545126647689 : Int) * (181032134429107749774933240802244676651321731511455 : Int) * (1707802239662798048991957952844370865554745291049857691384656707267082450413 : Int) = (711619421711344864618258479627352066985220767309894121762529379252777495 : Int) * 1350728659438883513702281 * 1264356262620687409196006920404018664075696689851973 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH3) = N3.frac (711619421711344864618258479627352066985220767309894121762529379252777495) (1707802239662798048991957952844370865554745291049857691384656707267082450413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1707802239662798048991957952844370865554745291049857691384656707267082450413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8539011198313990244959789764221854327773726455249288456923283536335412252065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1707802239662798048991957952844370865554745291049857691384656707267082450413 + (711619421711344864618258479627352066985220767309894121762529379252777495 : Int) * 5) * (8539011198313990244959789764221854327773726455249288456923283536335412252065 : Int) = (1711360336771354773315049245242507625889671394886407161993469354163346337888 : Int) * 5 * 1707802239662798048991957952844370865554745291049857691384656707267082450413 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH3)) = N3.frac (1711360336771354773315049245242507625889671394886407161993469354163346337888) (8539011198313990244959789764221854327773726455249288456923283536335412252065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8539011198313990244959789764221854327773726455249288456923283536335412252065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8539011198313990244959789764221854327773726455249288456923283536335412252065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1711360336771354773315049245242507625889671394886407161993469354163346337888 : Int) * 8539011198313990244959789764221854327773726455249288456923283536335412252065 = (1711360336771354773315049245242507625889671394886407161993469354163346337888 : Int) * 8539011198313990244959789764221854327773726455249288456923283536335412252065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH3)) = q11EdgeS005G020082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 2 3 q11EdgeS005G020082F01LogH3 q11EdgeS005G020082F01LogH2 q11EdgeS005G020082F01LogH3_exact hBridge32
theorem q11EdgeS005G020082F01LogH1_exact : hsum (q11EdgeS005G020082F01LogY ^ 2) 1 5 = q11EdgeS005G020082F01LogH1 := by
  have hBridge1 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge8 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F01LogH1 = N3.frac (3851356237891630027740918211612121823524209564891799745142921849699703473350373372708609278840827587) (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265) := by simp only [q11EdgeS005G020082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F01LogH2 = N3.frac (1711360336771354773315049245242507625889671394886407161993469354163346337888) (8539011198313990244959789764221854327773726455249288456923283536335412252065) := by simp only [q11EdgeS005G020082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8539011198313990244959789764221854327773726455249288456923283536335412252065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3930901129545126647689 : Int) * (1711360336771354773315049245242507625889671394886407161993469354163346337888 : Int) * (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 : Int) = (6727188280873246816655752856074512413913816729543237453498038248078619289567775540043160128340832 : Int) * 1350728659438883513702281 * 8539011198313990244959789764221854327773726455249288456923283536335412252065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH2) = N3.frac (6727188280873246816655752856074512413913816729543237453498038248078619289567775540043160128340832) (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 + (6727188280873246816655752856074512413913816729543237453498038248078619289567775540043160128340832 : Int) * 3) * (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 : Int) = (3851356237891630027740918211612121823524209564891799745142921849699703473350373372708609278840827587 : Int) * 3 * 11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH2)) = N3.frac (3851356237891630027740918211612121823524209564891799745142921849699703473350373372708609278840827587) (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3851356237891630027740918211612121823524209564891799745142921849699703473350373372708609278840827587 : Int) * 11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 = (3851356237891630027740918211612121823524209564891799745142921849699703473350373372708609278840827587 : Int) * 11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH2)) = q11EdgeS005G020082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 1 4 q11EdgeS005G020082F01LogH2 q11EdgeS005G020082F01LogH1 q11EdgeS005G020082F01LogH2_exact hBridge32
theorem q11EdgeS005G020082F01LogH0_exact : hsum (q11EdgeS005G020082F01LogY ^ 2) 0 6 = q11EdgeS005G020082F01LogH0 := by
  have hBridge1 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge8 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F01LogH0 = N3.frac (15594291227247387732514762950801523518525815283321137715885735155093535739109464428453822870722511841935618120153010418360908) (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465) := by simp only [q11EdgeS005G020082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F01LogH1 = N3.frac (3851356237891630027740918211612121823524209564891799745142921849699703473350373372708609278840827587) (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265) := by simp only [q11EdgeS005G020082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3930901129545126647689 : Int) * (3851356237891630027740918211612121823524209564891799745142921849699703473350373372708609278840827587 : Int) * (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 : Int) = (15139300585808877970715059791817007404687699219479804400867199868418998242471514569116648588216417711036465905327740996443 : Int) * 1350728659438883513702281 * 11533887148832270342772787376268141933330887244486769523068271434354874562182416791505698356137460265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH1) = N3.frac (15139300585808877970715059791817007404687699219479804400867199868418998242471514569116648588216417711036465905327740996443) (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 + (15139300585808877970715059791817007404687699219479804400867199868418998242471514569116648588216417711036465905327740996443 : Int) * 1) * (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 : Int) = (15594291227247387732514762950801523518525815283321137715885735155093535739109464428453822870722511841935618120153010418360908 : Int) * 1 * 15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH1)) = N3.frac (15594291227247387732514762950801523518525815283321137715885735155093535739109464428453822870722511841935618120153010418360908) (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15594291227247387732514762950801523518525815283321137715885735155093535739109464428453822870722511841935618120153010418360908 : Int) * 15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 = (15594291227247387732514762950801523518525815283321137715885735155093535739109464428453822870722511841935618120153010418360908 : Int) * 15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082F01LogY ^ 2) * q11EdgeS005G020082F01LogH1)) = q11EdgeS005G020082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 0 5 q11EdgeS005G020082F01LogH1 q11EdgeS005G020082F01LogH0 q11EdgeS005G020082F01LogH1_exact hBridge32
theorem q11EdgeS005G020082F01LogP0_exact : (q11EdgeS005G020082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082F01LogP0 := by
  have hBridge1 : q11EdgeS005G020082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082F01LogP1_exact : (q11EdgeS005G020082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082F01LogP1 := by
  have hBridge1 : q11EdgeS005G020082F01LogP1 = N3.frac (3930901129545126647689) (1350728659438883513702281) := by simp only [q11EdgeS005G020082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge10 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3930901129545126647689 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1 * 1350728659438883513702281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F01LogP0 * (q11EdgeS005G020082F01LogY ^ 2)) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3930901129545126647689 : Int) * 1350728659438883513702281 = (3930901129545126647689 : Int) * 1350728659438883513702281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F01LogP0 * (q11EdgeS005G020082F01LogY ^ 2)) = q11EdgeS005G020082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 0 q11EdgeS005G020082F01LogP0 q11EdgeS005G020082F01LogP1 q11EdgeS005G020082F01LogP0_exact hBridge19
theorem q11EdgeS005G020082F01LogP2_exact : (q11EdgeS005G020082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082F01LogP2 := by
  have hBridge1 : q11EdgeS005G020082F01LogP2 = N3.frac (15451983690259152550994513743782647129040721) (1824467911429563361033199019342018274279504602961) := by simp only [q11EdgeS005G020082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F01LogP1 = N3.frac (3930901129545126647689) (1350728659438883513702281) := by simp only [q11EdgeS005G020082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge10 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge9.trans hBridge8
  have hInt11 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1824467911429563361033199019342018274279504602961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3930901129545126647689 : Int) * (3930901129545126647689 : Int) * (1824467911429563361033199019342018274279504602961 : Int) = (15451983690259152550994513743782647129040721 : Int) * 1350728659438883513702281 * 1350728659438883513702281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F01LogP1 * (q11EdgeS005G020082F01LogY ^ 2)) = N3.frac (15451983690259152550994513743782647129040721) (1824467911429563361033199019342018274279504602961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1824467911429563361033199019342018274279504602961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1824467911429563361033199019342018274279504602961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15451983690259152550994513743782647129040721 : Int) * 1824467911429563361033199019342018274279504602961 = (15451983690259152550994513743782647129040721 : Int) * 1824467911429563361033199019342018274279504602961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F01LogP1 * (q11EdgeS005G020082F01LogY ^ 2)) = q11EdgeS005G020082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 1 q11EdgeS005G020082F01LogP1 q11EdgeS005G020082F01LogP2 q11EdgeS005G020082F01LogP1_exact hBridge19
theorem q11EdgeS005G020082F01LogP3_exact : (q11EdgeS005G020082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082F01LogP3 := by
  have hBridge1 : q11EdgeS005G020082F01LogP3 = N3.frac (60740220141752577134503639302014916230333650361578397437101543769) (2464361096194513779209174535128962287957785412770357419025478654065054041) := by simp only [q11EdgeS005G020082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F01LogP2 = N3.frac (15451983690259152550994513743782647129040721) (1824467911429563361033199019342018274279504602961) := by simp only [q11EdgeS005G020082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge10 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge9.trans hBridge8
  have hInt11 : (1824467911429563361033199019342018274279504602961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2464361096194513779209174535128962287957785412770357419025478654065054041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15451983690259152550994513743782647129040721 : Int) * (3930901129545126647689 : Int) * (2464361096194513779209174535128962287957785412770357419025478654065054041 : Int) = (60740220141752577134503639302014916230333650361578397437101543769 : Int) * 1824467911429563361033199019342018274279504602961 * 1350728659438883513702281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F01LogP2 * (q11EdgeS005G020082F01LogY ^ 2)) = N3.frac (60740220141752577134503639302014916230333650361578397437101543769) (2464361096194513779209174535128962287957785412770357419025478654065054041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2464361096194513779209174535128962287957785412770357419025478654065054041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2464361096194513779209174535128962287957785412770357419025478654065054041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60740220141752577134503639302014916230333650361578397437101543769 : Int) * 2464361096194513779209174535128962287957785412770357419025478654065054041 = (60740220141752577134503639302014916230333650361578397437101543769 : Int) * 2464361096194513779209174535128962287957785412770357419025478654065054041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F01LogP2 * (q11EdgeS005G020082F01LogY ^ 2)) = q11EdgeS005G020082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 2 q11EdgeS005G020082F01LogP2 q11EdgeS005G020082F01LogP3 q11EdgeS005G020082F01LogP2_exact hBridge19
theorem q11EdgeS005G020082F01LogP4_exact : (q11EdgeS005G020082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082F01LogP4 := by
  have hBridge1 : q11EdgeS005G020082F01LogP4 = N3.frac (238763799964034858082445399341507568732336789360735720503090619410853088988481676199841) (3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521) := by simp only [q11EdgeS005G020082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F01LogP3 = N3.frac (60740220141752577134503639302014916230333650361578397437101543769) (2464361096194513779209174535128962287957785412770357419025478654065054041) := by simp only [q11EdgeS005G020082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge10 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge9.trans hBridge8
  have hInt11 : (2464361096194513779209174535128962287957785412770357419025478654065054041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (60740220141752577134503639302014916230333650361578397437101543769 : Int) * (3930901129545126647689 : Int) * (3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521 : Int) = (238763799964034858082445399341507568732336789360735720503090619410853088988481676199841 : Int) * 2464361096194513779209174535128962287957785412770357419025478654065054041 * 1350728659438883513702281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F01LogP3 * (q11EdgeS005G020082F01LogY ^ 2)) = N3.frac (238763799964034858082445399341507568732336789360735720503090619410853088988481676199841) (3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (238763799964034858082445399341507568732336789360735720503090619410853088988481676199841 : Int) * 3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521 = (238763799964034858082445399341507568732336789360735720503090619410853088988481676199841 : Int) * 3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F01LogP3 * (q11EdgeS005G020082F01LogY ^ 2)) = q11EdgeS005G020082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 3 q11EdgeS005G020082F01LogP3 q11EdgeS005G020082F01LogP4 q11EdgeS005G020082F01LogP3_exact hBridge19
theorem q11EdgeS005G020082F01LogP5_exact : (q11EdgeS005G020082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082F01LogP5 := by
  have hBridge1 : q11EdgeS005G020082F01LogP5 = N3.frac (938556890973111292895520696305212285814404693120830741311770548471957576281180985553728832601311901164817449) (4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401) := by simp only [q11EdgeS005G020082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F01LogP4 = N3.frac (238763799964034858082445399341507568732336789360735720503090619410853088988481676199841) (3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521) := by simp only [q11EdgeS005G020082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge10 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge9.trans hBridge8
  have hInt11 : (3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (238763799964034858082445399341507568732336789360735720503090619410853088988481676199841 : Int) * (3930901129545126647689 : Int) * (4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401 : Int) = (938556890973111292895520696305212285814404693120830741311770548471957576281180985553728832601311901164817449 : Int) * 3328683159836153057077283514074499836459130517889399573757076893031709830355675841704386249967521 * 1350728659438883513702281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F01LogP4 * (q11EdgeS005G020082F01LogY ^ 2)) = N3.frac (938556890973111292895520696305212285814404693120830741311770548471957576281180985553728832601311901164817449) (4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (938556890973111292895520696305212285814404693120830741311770548471957576281180985553728832601311901164817449 : Int) * 4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401 = (938556890973111292895520696305212285814404693120830741311770548471957576281180985553728832601311901164817449 : Int) * 4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F01LogP4 * (q11EdgeS005G020082F01LogY ^ 2)) = q11EdgeS005G020082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 4 q11EdgeS005G020082F01LogP4 q11EdgeS005G020082F01LogP5 q11EdgeS005G020082F01LogP4_exact hBridge19
theorem q11EdgeS005G020082F01LogP6_exact : (q11EdgeS005G020082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082F01LogP6 := by
  have hBridge1 : q11EdgeS005G020082F01LogP6 = N3.frac (3689374342868565461527234408283468902193493514395075454028493051403429502929477072548071048145142295079613935498476151243022725361) (6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681) := by simp only [q11EdgeS005G020082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F01LogP5 = N3.frac (938556890973111292895520696305212285814404693120830741311770548471957576281180985553728832601311901164817449) (4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401) := by simp only [q11EdgeS005G020082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge10 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge9.trans hBridge8
  have hInt11 : (4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (938556890973111292895520696305212285814404693120830741311770548471957576281180985553728832601311901164817449 : Int) * (3930901129545126647689 : Int) * (6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681 : Int) = (3689374342868565461527234408283468902193493514395075454028493051403429502929477072548071048145142295079613935498476151243022725361 : Int) * 4496147742182273839695251916597317896427453848225586698841231733109701801116015270962397178105135764566978832394713615401 * 1350728659438883513702281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F01LogP5 * (q11EdgeS005G020082F01LogY ^ 2)) = N3.frac (3689374342868565461527234408283468902193493514395075454028493051403429502929477072548071048145142295079613935498476151243022725361) (6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3689374342868565461527234408283468902193493514395075454028493051403429502929477072548071048145142295079613935498476151243022725361 : Int) * 6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681 = (3689374342868565461527234408283468902193493514395075454028493051403429502929477072548071048145142295079613935498476151243022725361 : Int) * 6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F01LogP5 * (q11EdgeS005G020082F01LogY ^ 2)) = q11EdgeS005G020082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01LogY ^ 2) 5 q11EdgeS005G020082F01LogP5 q11EdgeS005G020082F01LogP6 q11EdgeS005G020082F01LogP5_exact hBridge19
def q11EdgeS005G020082F01LogPositive : QI := ⟨((1642991310575 : Rat) / 1099511627776), ((1642991310577 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082F01LogPositive_exact : logPos q11EdgeS005G020082F01LogArgument q11EdgeS005G020082F01LogK = q11EdgeS005G020082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082F01LogArgument q11EdgeS005G020082F01LogK q11EdgeS005G020082F01LogDown q11EdgeS005G020082F01LogUp q11EdgeS005G020082F01LogY q11EdgeS005G020082F01LogH0 q11EdgeS005G020082F01LogP6 q11EdgeS005G020082F01LogPositive
    q11EdgeS005G020082F01LogDown_exact q11EdgeS005G020082F01LogUp_exact q11EdgeS005G020082F01LogY_exact q11EdgeS005G020082F01LogH0_exact q11EdgeS005G020082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F01LogDown = N3.frac (612452712771) (549755813888) := by simp only [q11EdgeS005G020082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082F01LogUp = N3.frac (1224905425543) (1099511627776) := by simp only [q11EdgeS005G020082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082F01LogY = N3.frac (62696898883) (1162208526659) := by simp only [q11EdgeS005G020082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082F01LogH0 = N3.frac (15594291227247387732514762950801523518525815283321137715885735155093535739109464428453822870722511841935618120153010418360908) (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465) := by simp only [q11EdgeS005G020082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082F01LogP6 = N3.frac (3689374342868565461527234408283468902193493514395075454028493051403429502929477072548071048145142295079613935498476151243022725361) (6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681) := by simp only [q11EdgeS005G020082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (612452712771 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1162208526659 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1162208526659 ≤ (62696898883 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G020082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62696898883 : Int) * (15594291227247387732514762950801523518525815283321137715885735155093535739109464428453822870722511841935618120153010418360908 : Int) * (18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435 : Int) = (977713700226783443091372744031117823843359418043521367789405519801017732641892759739054720560482106105607528275335838688019375476065764 : Int) * 1162208526659 * 15579151926661578854544047891009706511121127584101657911484867955225116740866992913884706222134295424224581654247682677364465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogH0) = N3.frac (977713700226783443091372744031117823843359418043521367789405519801017732641892759739054720560482106105607528275335838688019375476065764) (18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (977713700226783443091372744031117823843359418043521367789405519801017732641892759739054720560482106105607528275335838688019375476065764 : Int) * (18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435 : Int) = (1955427400453566886182745488062235647686718836087042735578811039602035465283785519478109441120964212211215056550671677376038750952131528 : Int) * 1 * 18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogH0)) = N3.frac (1955427400453566886182745488062235647686718836087042735578811039602035465283785519478109441120964212211215056550671677376038750952131528) (18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7058180259819139614668064185140859347025163915529361491300147205371306151022030316599903167777194283658071439832242254911823412296516261071829465890693365779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62696898883 : Int) * (3689374342868565461527234408283468902193493514395075454028493051403429502929477072548071048145142295079613935498476151243022725361 : Int) * (7058180259819139614668064185140859347025163915529361491300147205371306151022030316599903167777194283658071439832242254911823412296516261071829465890693365779 : Int) = (231312330116365020900639242446786987361300479772544350654379743844708940784588376297613265662255811182253103348625643455070810571229696671763 : Int) * 1162208526659 * 6073075612437025596275882351593635510229390723199868355389636815630739478434503413986798973078514277221306954293846724053527052808113656250429681 := by decide +kernel
  have hBridge31 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) = N3.frac (231312330116365020900639242446786987361300479772544350654379743844708940784588376297613265662255811182253103348625643455070810571229696671763) (7058180259819139614668064185140859347025163915529361491300147205371306151022030316599903167777194283658071439832242254911823412296516261071829465890693365779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1162208526659 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (62696898883 : Int) * (62696898883 : Int) * (1350728659438883513702281 : Int) = (3930901129545126647689 : Int) * 1162208526659 * 1162208526659 := by decide +kernel
  have hBridge36 : (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) = N3.frac (3930901129545126647689) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G020082F01LogY ^ 2) = (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogY) := pow_two q11EdgeS005G020082F01LogY
  have hBridge38 : (q11EdgeS005G020082F01LogY ^ 2) = N3.frac (3930901129545126647689) (1350728659438883513702281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1350728659438883513702281 - (3930901129545126647689 : Int) * 1) * (1350728659438883513702281 : Int) = (1346797758309338387054592 : Int) * 1 * 1350728659438883513702281 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2)) = N3.frac (1346797758309338387054592) (1350728659438883513702281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7058180259819139614668064185140859347025163915529361491300147205371306151022030316599903167777194283658071439832242254911823412296516261071829465890693365779 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1350728659438883513702281 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7037639488316310958524469265332431007641474241959167349598907047055650118116983690822397517949589939770927361080237245561443610319965573701581944548730339328 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1346797758309338387054592 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (231312330116365020900639242446786987361300479772544350654379743844708940784588376297613265662255811182253103348625643455070810571229696671763 : Int) * 1350728659438883513702281 * (7037639488316310958524469265332431007641474241959167349598907047055650118116983690822397517949589939770927361080237245561443610319965573701581944548730339328 : Int) = (231312330116365020900639242446786987361300479772544350654379743844708940784588376297613265662255811182253103348625643455070810571229696671763 : Int) * 7058180259819139614668064185140859347025163915529361491300147205371306151022030316599903167777194283658071439832242254911823412296516261071829465890693365779 * (1346797758309338387054592 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) / ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2))) = N3.frac (231312330116365020900639242446786987361300479772544350654379743844708940784588376297613265662255811182253103348625643455070810571229696671763) (7037639488316310958524469265332431007641474241959167349598907047055650118116983690822397517949589939770927361080237245561443610319965573701581944548730339328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (7037639488316310958524469265332431007641474241959167349598907047055650118116983690822397517949589939770927361080237245561443610319965573701581944548730339328 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3518819744158155479262234632666215503820737120979583674799453523527825059058491845411198758974794969885463680540118622780721805159982786850790972274365169664 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (231312330116365020900639242446786987361300479772544350654379743844708940784588376297613265662255811182253103348625643455070810571229696671763 : Int) * (3518819744158155479262234632666215503820737120979583674799453523527825059058491845411198758974794969885463680540118622780721805159982786850790972274365169664 : Int) = (231312330116365020900639242446786987361300479772544350654379743844708940784588376297613265662255811182253103348625643455070810571229696671763 : Int) * 1 * 7037639488316310958524469265332431007641474241959167349598907047055650118116983690822397517949589939770927361080237245561443610319965573701581944548730339328 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) / ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2)))) = N3.frac (231312330116365020900639242446786987361300479772544350654379743844708940784588376297613265662255811182253103348625643455070810571229696671763) (3518819744158155479262234632666215503820737120979583674799453523527825059058491845411198758974794969885463680540118622780721805159982786850790972274365169664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G020082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G020082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G020082F01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G020082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1224905425543 : Int) * 549755813888 - (612452712771 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G020082F01LogUp - q11EdgeS005G020082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1224905425542 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (612452712771 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1224905425542 : Int) = (1 : Int) * 1099511627776 * (612452712771 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G020082F01LogUp - q11EdgeS005G020082F01LogDown) / q11EdgeS005G020082F01LogDown) = N3.frac (1) (1224905425542) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3518819744158155479262234632666215503820737120979583674799453523527825059058491845411198758974794969885463680540118622780721805159982786850790972274365169664 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1955427400453566886182745488062235647686718836087042735578811039602035465283785519478109441120964212211215056550671677376038750952131528 : Int) * 3518819744158155479262234632666215503820737120979583674799453523527825059058491845411198758974794969885463680540118622780721805159982786850790972274365169664 - (231312330116365020900639242446786987361300479772544350654379743844708940784588376297613265662255811182253103348625643455070810571229696671763 : Int) * 18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435) * (1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640 : Int) = (146309179970417734471009735378399116294521601729898871659533403490722294301003864031925473230721541152752728504740832369259739974502469526174264108530342503277 : Int) * 18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435 * 3518819744158155479262234632666215503820737120979583674799453523527825059058491845411198758974794969885463680540118622780721805159982786850790972274365169664 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) / ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2))))) = N3.frac (146309179970417734471009735378399116294521601729898871659533403490722294301003864031925473230721541152752728504740832369259739974502469526174264108530342503277) (1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G020082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((146309179970417734471009735378399116294521601729898871659533403490722294301003864031925473230721541152752728504740832369259739974502469526174264108530342503277 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640) * (129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000 : Int) = (193060433204944207356133363702222260420553895486933532882196841009289395256424318388031322212090482894387312476810587019878357882453176847955689613933193015470292273699022301 : Int) * 1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) / ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2))))) + ((q11EdgeS005G020082F01LogK : Rat) * L2.lo)) = N3.frac (193060433204944207356133363702222260420553895486933532882196841009289395256424318388031322212090482894387312476810587019878357882453176847955689613933193015470292273699022301) (129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3518819744158155479262234632666215503820737120979583674799453523527825059058491845411198758974794969885463680540118622780721805159982786850790972274365169664 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (451581867166963286505320111192164322990327930525713238265929868852737549245839786827770507401765354468634505669315223256859298328864457645851508108543530106880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1955427400453566886182745488062235647686718836087042735578811039602035465283785519478109441120964212211215056550671677376038750952131528 : Int) * 3518819744158155479262234632666215503820737120979583674799453523527825059058491845411198758974794969885463680540118622780721805159982786850790972274365169664 + (231312330116365020900639242446786987361300479772544350654379743844708940784588376297613265662255811182253103348625643455070810571229696671763 : Int) * 18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435) * (451581867166963286505320111192164322990327930525713238265929868852737549245839786827770507401765354468634505669315223256859298328864457645851508108543530106880 : Int) = (48769726656805970860501308326488403262246095251959713286967609449957432724468874819269959121257096771655762813905147568049772805415976643566134651798926586929 : Int) * 18106223207282074781042386766628327216158084887805551953386059421215344908074303728729737682619749459423096421913840233524711316811772435 * 3518819744158155479262234632666215503820737120979583674799453523527825059058491845411198758974794969885463680540118622780721805159982786850790972274365169664 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) / ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2))))) = N3.frac (48769726656805970860501308326488403262246095251959713286967609449957432724468874819269959121257096771655762813905147568049772805415976643566134651798926586929) (451581867166963286505320111192164322990327930525713238265929868852737549245839786827770507401765354468634505669315223256859298328864457645851508108543530106880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (451581867166963286505320111192164322990327930525713238265929868852737549245839786827770507401765354468634505669315223256859298328864457645851508108543530106880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1224905425542 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((48769726656805970860501308326488403262246095251959713286967609449957432724468874819269959121257096771655762813905147568049772805415976643566134651798926586929 : Int) * 1224905425542 + (1 : Int) * 451581867166963286505320111192164322990327930525713238265929868852737549245839786827770507401765354468634505669315223256859298328864457645851508108543530106880) * (1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640 : Int) = (146309179971523912745476941729425791645617600949914136445565821058807722766138110252704657962567593660311439930169641860190912180269371892135526196763809602707 : Int) * 451581867166963286505320111192164322990327930525713238265929868852737549245839786827770507401765354468634505669315223256859298328864457645851508108543530106880 * 1224905425542 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) / ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2))))) + ((q11EdgeS005G020082F01LogUp - q11EdgeS005G020082F01LogDown) / q11EdgeS005G020082F01LogDown)) = N3.frac (146309179971523912745476941729425791645617600949914136445565821058807722766138110252704657962567593660311439930169641860190912180269371892135526196763809602707) (1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G020082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((146309179971523912745476941729425791645617600949914136445565821058807722766138110252704657962567593660311439930169641860190912180269371892135526196763809602707 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640) * (129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000 : Int) = (193060433205049700737364356739830259752040399077247277496223328851013763151048058148801701281163310350720981611888960129480616492204190957138277988853718933029449554492332579 : Int) * 1354745601500889859515960333576492968970983791577139714797789606558212647737519360483311522205296063405903517007945669770577894986593372937554524325630590320640 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) / ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2))))) + ((q11EdgeS005G020082F01LogUp - q11EdgeS005G020082F01LogDown) / q11EdgeS005G020082F01LogDown)) + ((q11EdgeS005G020082F01LogK : Rat) * L2.hi)) = N3.frac (193060433205049700737364356739830259752040399077247277496223328851013763151048058148801701281163310350720981611888960129480616492204190957138277988853718933029449554492332579) (129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1642991310575 : Int) * 129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000 ≤ (193060433204944207356133363702222260420553895486933532882196841009289395256424318388031322212090482894387312476810587019878357882453176847955689613933193015470292273699022301 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (193060433204944207356133363702222260420553895486933532882196841009289395256424318388031322212090482894387312476810587019878357882453176847955689613933193015470292273699022301 : Int) * 1099511627776 < ((1642991310575 : Int)+1) * 129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) / ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2))))) + ((q11EdgeS005G020082F01LogK : Rat) * L2.lo))) = N3.frac (1642991310575) 1099511627776 := root129_rdn_cert (1642991310575 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1642991310577 : Int)-1) * 129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000 < (193060433205049700737364356739830259752040399077247277496223328851013763151048058148801701281163310350720981611888960129480616492204190957138277988853718933029449554492332579 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (193060433205049700737364356739830259752040399077247277496223328851013763151048058148801701281163310350720981611888960129480616492204190957138277988853718933029449554492332579 : Int) * 1099511627776 ≤ (1642991310577 : Int) * 129198608541573511077495606763505265137766245992387744407443009048291458867790161178904678555039984074201919270319525696809567927035653394465877945483264000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) / ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2))))) + ((q11EdgeS005G020082F01LogUp - q11EdgeS005G020082F01LogDown) / q11EdgeS005G020082F01LogDown)) + ((q11EdgeS005G020082F01LogK : Rat) * L2.hi))) = N3.frac (1642991310577) 1099511627776 := root129_rup_cert (1642991310577 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G020082F01LogPositive.lo = N3.frac (1642991310575) (1099511627776) := by simp only [q11EdgeS005G020082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G020082F01LogPositive.hi = N3.frac (1642991310577) (1099511627776) := by simp only [q11EdgeS005G020082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1642991310575 : Int) * 1099511627776 = (1642991310575 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) / ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2))))) + ((q11EdgeS005G020082F01LogK : Rat) * L2.lo))) = q11EdgeS005G020082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1642991310577 : Int) * 1099511627776 = (1642991310577 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G020082F01LogY * q11EdgeS005G020082F01LogP6) / ((1 : Rat) - (q11EdgeS005G020082F01LogY ^ 2))))) + ((q11EdgeS005G020082F01LogUp - q11EdgeS005G020082F01LogDown) / q11EdgeS005G020082F01LogDown)) + ((q11EdgeS005G020082F01LogK : Rat) * L2.hi))) = q11EdgeS005G020082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G020082F01LogValue : QI := ⟨((1642991310575 : Rat) / 1099511627776), ((1642991310577 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082F01LogValue_exact : logI q11EdgeS005G020082F01LogArgument = q11EdgeS005G020082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082F01LogArgument q11EdgeS005G020082F01LogK q11EdgeS005G020082F01LogPositive q11EdgeS005G020082F01LogValue q11EdgeS005G020082F01LogK_exact q11EdgeS005G020082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F01LogArgument = N3.frac (2476499061939401833362918770943198588551290201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (2476499061939401833362918770943198588551290201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082F01LogPositive.lo = N3.frac (1642991310575) (1099511627776) := by simp only [q11EdgeS005G020082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082F01LogPositive.hi = N3.frac (1642991310577) (1099511627776) := by simp only [q11EdgeS005G020082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082F01LogValue.lo = N3.frac (1642991310575) (1099511627776) := by simp only [q11EdgeS005G020082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082F01LogValue.hi = N3.frac (1642991310577) (1099511627776) := by simp only [q11EdgeS005G020082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1642991310575 : Int) * 1099511627776 = (1642991310575 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082F01LogPositive.lo = q11EdgeS005G020082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1642991310577 : Int) * 1099511627776 = (1642991310577 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082F01LogPositive.hi = q11EdgeS005G020082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082F01AtanMagnitude : Rat := ((44603510747718311640101 : Rat) / 22068663097650000000000)
def q11EdgeS005G020082F01AtanReduced : Rat := ((22068663097650000000000 : Rat) / 44603510747718311640101)
def q11EdgeS005G020082F01AtanRatio : Rat := ((-466184552418311640101 : Rat) / 111275684593086623280202)
def q11EdgeS005G020082F01AtanDown : Rat := ((-2303177635 : Rat) / 549755813888)
def q11EdgeS005G020082F01AtanUp : Rat := ((-4606355269 : Rat) / 1099511627776)
def q11EdgeS005G020082F01AtanIndex : Nat := 2
theorem q11EdgeS005G020082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082F01AtanArgument = q11EdgeS005G020082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082F01AtanArgument = N3.frac (44603510747718311640101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 22068663097650000000000 ≤ (44603510747718311640101 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G020082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082F01AtanMagnitude = N3.frac (44603510747718311640101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44603510747718311640101 : Int) * 22068663097650000000000 = (44603510747718311640101 : Int) * 22068663097650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082F01AtanArgument = q11EdgeS005G020082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082F01AtanMagnitude = q11EdgeS005G020082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G020082F01AtanMagnitude = N3.frac (44603510747718311640101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 22068663097650000000000 < (44603510747718311640101 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (22068663097650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (44603510747718311640101 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44603510747718311640101 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 22068663097650000000000 * (44603510747718311640101 : Int) = (22068663097650000000000 : Int) * 1 * (44603510747718311640101 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G020082F01AtanMagnitude) = N3.frac (22068663097650000000000) (44603510747718311640101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G020082F01AtanReduced = N3.frac (22068663097650000000000) (44603510747718311640101) := by simp only [q11EdgeS005G020082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (44603510747718311640101 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (44603510747718311640101 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (22068663097650000000000 : Int) * 44603510747718311640101 = (22068663097650000000000 : Int) * 44603510747718311640101 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G020082F01AtanMagnitude) = q11EdgeS005G020082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G020082F01AtanIndex_exact : atIdx q11EdgeS005G020082F01AtanReduced = q11EdgeS005G020082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G020082F01AtanReduced = N3.frac (22068663097650000000000) (44603510747718311640101) := by simp only [q11EdgeS005G020082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (44603510747718311640101 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 44603510747718311640101 ≤ (22068663097650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (44603510747718311640101 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 44603510747718311640101 ≤ (22068663097650000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (44603510747718311640101 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (22068663097650000000000 : Int) * 8 < (5 : Int) * 44603510747718311640101 := by decide +kernel
  have hBridge37 : q11EdgeS005G020082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G020082F01AtanIndex]
theorem q11EdgeS005G020082F01AtanRatio_exact : (q11EdgeS005G020082F01AtanReduced - (q11EdgeS005G020082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082F01AtanReduced * ((q11EdgeS005G020082F01AtanIndex : Rat) / 4)) = q11EdgeS005G020082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G020082F01AtanReduced = N3.frac (22068663097650000000000) (44603510747718311640101) := by simp only [q11EdgeS005G020082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G020082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G020082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G020082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (44603510747718311640101 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (89207021495436623280202 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((22068663097650000000000 : Int) * 2 - (1 : Int) * 44603510747718311640101) * (89207021495436623280202 : Int) = (-466184552418311640101 : Int) * 44603510747718311640101 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082F01AtanReduced - ((q11EdgeS005G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-466184552418311640101) (89207021495436623280202) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (44603510747718311640101 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (44603510747718311640101 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22068663097650000000000 : Int) * (1 : Int) * (44603510747718311640101 : Int) = (11034331548825000000000 : Int) * 44603510747718311640101 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F01AtanReduced * ((q11EdgeS005G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (11034331548825000000000) (44603510747718311640101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (44603510747718311640101 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44603510747718311640101 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 44603510747718311640101 + (11034331548825000000000 : Int) * 1) * (44603510747718311640101 : Int) = (55637842296543311640101 : Int) * 1 * 44603510747718311640101 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082F01AtanReduced * ((q11EdgeS005G020082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (55637842296543311640101) (44603510747718311640101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (89207021495436623280202 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (44603510747718311640101 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (111275684593086623280202 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55637842296543311640101 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-466184552418311640101 : Int) * 44603510747718311640101 * (111275684593086623280202 : Int) = (-466184552418311640101 : Int) * 89207021495436623280202 * (55637842296543311640101 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082F01AtanReduced - ((q11EdgeS005G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082F01AtanReduced * ((q11EdgeS005G020082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-466184552418311640101) (111275684593086623280202) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082F01AtanRatio = N3.frac (-466184552418311640101) (111275684593086623280202) := by simp only [q11EdgeS005G020082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (111275684593086623280202 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (111275684593086623280202 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-466184552418311640101 : Int) * 111275684593086623280202 = (-466184552418311640101 : Int) * 111275684593086623280202 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082F01AtanReduced - ((q11EdgeS005G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082F01AtanReduced * ((q11EdgeS005G020082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082F01AtanDown_exact : rdn q11EdgeS005G020082F01AtanRatio = q11EdgeS005G020082F01AtanDown := by
  have hBridge1 : q11EdgeS005G020082F01AtanRatio = N3.frac (-466184552418311640101) (111275684593086623280202) := by simp only [q11EdgeS005G020082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (111275684593086623280202 : Nat) := by decide +kernel
  have hInt3 : (-4606355270 : Int) * 111275684593086623280202 ≤ (-466184552418311640101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-466184552418311640101 : Int) * 1099511627776 < ((-4606355270 : Int)+1) * 111275684593086623280202 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082F01AtanRatio) = N3.frac (-4606355270) 1099511627776 := root129_rdn_cert (-4606355270 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-4606355270 : Int) * 549755813888 = (-2303177635 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082F01AtanRatio) = q11EdgeS005G020082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082F01AtanUp_exact : rup q11EdgeS005G020082F01AtanRatio = q11EdgeS005G020082F01AtanUp := by
  have hBridge1 : q11EdgeS005G020082F01AtanRatio = N3.frac (-466184552418311640101) (111275684593086623280202) := by simp only [q11EdgeS005G020082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (111275684593086623280202 : Nat) := by decide +kernel
  have hInt3 : ((-4606355269 : Int)-1) * 111275684593086623280202 < (-466184552418311640101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-466184552418311640101 : Int) * 1099511627776 ≤ (-4606355269 : Int) * 111275684593086623280202 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082F01AtanRatio) = N3.frac (-4606355269) 1099511627776 := root129_rup_cert (-4606355269 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082F01AtanUp = N3.frac (-4606355269) (1099511627776) := by simp only [q11EdgeS005G020082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-4606355269 : Int) * 1099511627776 = (-4606355269 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082F01AtanRatio) = q11EdgeS005G020082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082F01AtanH0 : Rat := ((158867959529141376173050106245382007867625404222241874211520808104044498576435116611364609672231532615071129331744271387 : Rat) / (63 * 2 ^ 390))
def q11EdgeS005G020082F01AtanH1 : Rat := ((175215841359466937125617589237793553123392911115311545247528497620466610290799005002813599594301 : Rat) / (63 * 2 ^ 312))
def q11EdgeS005G020082F01AtanH2 : Rat := ((1739218275160036463954593211656040727206299650096133944564674104862794967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS005G020082F01AtanH3 : Rat := ((822083448583379524991613629980001812467758712749 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G020082F01AtanH4 : Rat := ((302227114754114995700269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G020082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082F01AtanP1 : Rat := ((5304627218364193225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G020082F01AtanP2 : Rat := ((28139069925810238112025032805135900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G020082F01AtanP3 : Rat := ((149267276227906288416890263471503096622351451461898265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G020082F01AtanP4 : Rat := ((791807256289638199406001248706453903238995784942972211972708475229875390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G020082F01AtanP5 : Rat := ((4200242323412287322188110526355107346504345925130212794127882341847400115436557966109853515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G020082F01AtanP6 : Rat := ((22280719752498077762460400338589910792828424589477727200851375985694993587379064445167262865554351537383056640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G020082F01AtanH6_exact : hsum (-q11EdgeS005G020082F01AtanDown ^ 2) 6 0 = q11EdgeS005G020082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge8 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (-5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082F01AtanH5_exact : hsum (-q11EdgeS005G020082F01AtanDown ^ 2) 5 1 = q11EdgeS005G020082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge8 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (-5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5304627218364193225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH6)) = q11EdgeS005G020082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F01AtanDown ^ 2) 5 0 q11EdgeS005G020082F01AtanH6 q11EdgeS005G020082F01AtanH5 q11EdgeS005G020082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5191e2bdf6ca4ae8 : q11EdgeS005G020082F01AtanH4 = N3.frac (302227114754114995700269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanH4_exact : hsum (-q11EdgeS005G020082F01AtanDown ^ 2) 4 2 = q11EdgeS005G020082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge8 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (-5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F01AtanH4 = N3.frac (302227114754114995700269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5191e2bdf6ca4ae8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5304627218364193225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-482238838033108475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH5) = N3.frac (-482238838033108475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-482238838033108475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302227114754114995700269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH5)) = N3.frac (302227114754114995700269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302227114754114995700269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302227114754114995700269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH5)) = q11EdgeS005G020082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F01AtanDown ^ 2) 4 1 q11EdgeS005G020082F01AtanH5 q11EdgeS005G020082F01AtanH4 q11EdgeS005G020082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0a86b96c2675324e : q11EdgeS005G020082F01AtanH3 = N3.frac (822083448583379524991613629980001812467758712749) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanH3_exact : hsum (-q11EdgeS005G020082F01AtanDown ^ 2) 3 3 = q11EdgeS005G020082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge8 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (-5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F01AtanH3 = N3.frac (822083448583379524991613629980001812467758712749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0a86b96c2675324e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F01AtanH4 = N3.frac (302227114754114995700269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5191e2bdf6ca4ae8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5304627218364193225 : Int) * (302227114754114995700269 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1603202179052356851298346129626584100477525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH4) = N3.frac (-1603202179052356851298346129626584100477525) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1603202179052356851298346129626584100477525 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (822083448583379524991613629980001812467758712749 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH4)) = N3.frac (822083448583379524991613629980001812467758712749) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (822083448583379524991613629980001812467758712749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (822083448583379524991613629980001812467758712749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH4)) = q11EdgeS005G020082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F01AtanDown ^ 2) 3 2 q11EdgeS005G020082F01AtanH4 q11EdgeS005G020082F01AtanH3 q11EdgeS005G020082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_be6efbc1fab918ff : q11EdgeS005G020082F01AtanH2 = N3.frac (1739218275160036463954593211656040727206299650096133944564674104862794967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanH2_exact : hsum (-q11EdgeS005G020082F01AtanDown ^ 2) 2 4 = q11EdgeS005G020082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge8 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (-5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F01AtanH2 = N3.frac (1739218275160036463954593211656040727206299650096133944564674104862794967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_be6efbc1fab918ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F01AtanH3 = N3.frac (822083448583379524991613629980001812467758712749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0a86b96c2675324e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-5304627218364193225 : Int) * (822083448583379524991613629980001812467758712749 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-4360846237122095793053127553937362275962178160693467256399906925525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH3) = N3.frac (-4360846237122095793053127553937362275962178160693467256399906925525) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-4360846237122095793053127553937362275962178160693467256399906925525 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1739218275160036463954593211656040727206299650096133944564674104862794967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH3)) = N3.frac (1739218275160036463954593211656040727206299650096133944564674104862794967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1739218275160036463954593211656040727206299650096133944564674104862794967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1739218275160036463954593211656040727206299650096133944564674104862794967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH3)) = q11EdgeS005G020082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F01AtanDown ^ 2) 2 3 q11EdgeS005G020082F01AtanH3 q11EdgeS005G020082F01AtanH2 q11EdgeS005G020082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9e82266ff716c549 : q11EdgeS005G020082F01AtanH1 = N3.frac (175215841359466937125617589237793553123392911115311545247528497620466610290799005002813599594301) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanH1_exact : hsum (-q11EdgeS005G020082F01AtanDown ^ 2) 1 5 = q11EdgeS005G020082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge8 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (-5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F01AtanH1 = N3.frac (175215841359466937125617589237793553123392911115311545247528497620466610290799005002813599594301) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9e82266ff716c549
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F01AtanH2 = N3.frac (1739218275160036463954593211656040727206299650096133944564674104862794967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_be6efbc1fab918ff
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-5304627218364193225 : Int) * (1739218275160036463954593211656040727206299650096133944564674104862794967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-1845180920218070849035096427518777610194234257627287189759271199851589644165116257509099715 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH2) = N3.frac (-1845180920218070849035096427518777610194234257627287189759271199851589644165116257509099715) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-1845180920218070849035096427518777610194234257627287189759271199851589644165116257509099715 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (175215841359466937125617589237793553123392911115311545247528497620466610290799005002813599594301 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH2)) = N3.frac (175215841359466937125617589237793553123392911115311545247528497620466610290799005002813599594301) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (175215841359466937125617589237793553123392911115311545247528497620466610290799005002813599594301 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (175215841359466937125617589237793553123392911115311545247528497620466610290799005002813599594301 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH2)) = q11EdgeS005G020082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F01AtanDown ^ 2) 1 4 q11EdgeS005G020082F01AtanH2 q11EdgeS005G020082F01AtanH1 q11EdgeS005G020082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1d873c2ef115eadb : q11EdgeS005G020082F01AtanH0 = N3.frac (158867959529141376173050106245382007867625404222241874211520808104044498576435116611364609672231532615071129331744271387) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanH0_exact : hsum (-q11EdgeS005G020082F01AtanDown ^ 2) 0 6 = q11EdgeS005G020082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge8 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (-5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F01AtanH0 = N3.frac (158867959529141376173050106245382007867625404222241874211520808104044498576435116611364609672231532615071129331744271387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d873c2ef115eadb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F01AtanH1 = N3.frac (175215841359466937125617589237793553123392911115311545247528497620466610290799005002813599594301) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9e82266ff716c549
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-5304627218364193225 : Int) * (175215841359466937125617589237793553123392911115311545247528497620466610290799005002813599594301 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-929454721164010858983438397042994456104516274806753646710901874251606241636573857711867464447248661194725172810725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH1) = N3.frac (-929454721164010858983438397042994456104516274806753646710901874251606241636573857711867464447248661194725172810725) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-929454721164010858983438397042994456104516274806753646710901874251606241636573857711867464447248661194725172810725 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158867959529141376173050106245382007867625404222241874211520808104044498576435116611364609672231532615071129331744271387 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH1)) = N3.frac (158867959529141376173050106245382007867625404222241874211520808104044498576435116611364609672231532615071129331744271387) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158867959529141376173050106245382007867625404222241874211520808104044498576435116611364609672231532615071129331744271387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158867959529141376173050106245382007867625404222241874211520808104044498576435116611364609672231532615071129331744271387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082F01AtanDown ^ 2)) * q11EdgeS005G020082F01AtanH1)) = q11EdgeS005G020082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F01AtanDown ^ 2) 0 5 q11EdgeS005G020082F01AtanH1 q11EdgeS005G020082F01AtanH0 q11EdgeS005G020082F01AtanH1_exact hBridge33
theorem q11EdgeS005G020082F01AtanP0_exact : (q11EdgeS005G020082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G020082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_00fd0f9c823abb01 : q11EdgeS005G020082F01AtanP1 = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanP1_exact : (q11EdgeS005G020082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G020082F01AtanP1 = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_00fd0f9c823abb01
  have hBridge2 : q11EdgeS005G020082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge10 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5304627218364193225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F01AtanP0 * (q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5304627218364193225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (5304627218364193225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F01AtanP0 * (q11EdgeS005G020082F01AtanDown ^ 2)) = q11EdgeS005G020082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01AtanDown ^ 2) 0 q11EdgeS005G020082F01AtanP0 q11EdgeS005G020082F01AtanP1 q11EdgeS005G020082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5f5f5d2b49277b5b : q11EdgeS005G020082F01AtanP2 = N3.frac (28139069925810238112025032805135900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanP2_exact : (q11EdgeS005G020082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G020082F01AtanP2 = N3.frac (28139069925810238112025032805135900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5f5f5d2b49277b5b
  have hBridge2 : q11EdgeS005G020082F01AtanP1 = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_00fd0f9c823abb01
  have hBridge3 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge10 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5304627218364193225 : Int) * (5304627218364193225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (28139069925810238112025032805135900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F01AtanP1 * (q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (28139069925810238112025032805135900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28139069925810238112025032805135900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (28139069925810238112025032805135900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F01AtanP1 * (q11EdgeS005G020082F01AtanDown ^ 2)) = q11EdgeS005G020082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01AtanDown ^ 2) 1 q11EdgeS005G020082F01AtanP1 q11EdgeS005G020082F01AtanP2 q11EdgeS005G020082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ffafc280efbd0ce8 : q11EdgeS005G020082F01AtanP3 = N3.frac (149267276227906288416890263471503096622351451461898265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanP3_exact : (q11EdgeS005G020082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G020082F01AtanP3 = N3.frac (149267276227906288416890263471503096622351451461898265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffafc280efbd0ce8
  have hBridge2 : q11EdgeS005G020082F01AtanP2 = N3.frac (28139069925810238112025032805135900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5f5f5d2b49277b5b
  have hBridge3 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge10 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28139069925810238112025032805135900625 : Int) * (5304627218364193225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (149267276227906288416890263471503096622351451461898265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F01AtanP2 * (q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (149267276227906288416890263471503096622351451461898265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149267276227906288416890263471503096622351451461898265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (149267276227906288416890263471503096622351451461898265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F01AtanP2 * (q11EdgeS005G020082F01AtanDown ^ 2)) = q11EdgeS005G020082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01AtanDown ^ 2) 2 q11EdgeS005G020082F01AtanP2 q11EdgeS005G020082F01AtanP3 q11EdgeS005G020082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0b7bc0d8d120502c : q11EdgeS005G020082F01AtanP4 = N3.frac (791807256289638199406001248706453903238995784942972211972708475229875390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanP4_exact : (q11EdgeS005G020082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G020082F01AtanP4 = N3.frac (791807256289638199406001248706453903238995784942972211972708475229875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b7bc0d8d120502c
  have hBridge2 : q11EdgeS005G020082F01AtanP3 = N3.frac (149267276227906288416890263471503096622351451461898265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffafc280efbd0ce8
  have hBridge3 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge10 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149267276227906288416890263471503096622351451461898265625 : Int) * (5304627218364193225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (791807256289638199406001248706453903238995784942972211972708475229875390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F01AtanP3 * (q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (791807256289638199406001248706453903238995784942972211972708475229875390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (791807256289638199406001248706453903238995784942972211972708475229875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (791807256289638199406001248706453903238995784942972211972708475229875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F01AtanP3 * (q11EdgeS005G020082F01AtanDown ^ 2)) = q11EdgeS005G020082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01AtanDown ^ 2) 3 q11EdgeS005G020082F01AtanP3 q11EdgeS005G020082F01AtanP4 q11EdgeS005G020082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_21f081ecd17daa0c : q11EdgeS005G020082F01AtanP5 = N3.frac (4200242323412287322188110526355107346504345925130212794127882341847400115436557966109853515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanP5_exact : (q11EdgeS005G020082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G020082F01AtanP5 = N3.frac (4200242323412287322188110526355107346504345925130212794127882341847400115436557966109853515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21f081ecd17daa0c
  have hBridge2 : q11EdgeS005G020082F01AtanP4 = N3.frac (791807256289638199406001248706453903238995784942972211972708475229875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b7bc0d8d120502c
  have hBridge3 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge10 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (791807256289638199406001248706453903238995784942972211972708475229875390625 : Int) * (5304627218364193225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4200242323412287322188110526355107346504345925130212794127882341847400115436557966109853515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F01AtanP4 * (q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (4200242323412287322188110526355107346504345925130212794127882341847400115436557966109853515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4200242323412287322188110526355107346504345925130212794127882341847400115436557966109853515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4200242323412287322188110526355107346504345925130212794127882341847400115436557966109853515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F01AtanP4 * (q11EdgeS005G020082F01AtanDown ^ 2)) = q11EdgeS005G020082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01AtanDown ^ 2) 4 q11EdgeS005G020082F01AtanP4 q11EdgeS005G020082F01AtanP5 q11EdgeS005G020082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_30db80272dc96f3f : q11EdgeS005G020082F01AtanP6 = N3.frac (22280719752498077762460400338589910792828424589477727200851375985694993587379064445167262865554351537383056640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanP6_exact : (q11EdgeS005G020082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G020082F01AtanP6 = N3.frac (22280719752498077762460400338589910792828424589477727200851375985694993587379064445167262865554351537383056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_30db80272dc96f3f
  have hBridge2 : q11EdgeS005G020082F01AtanP5 = N3.frac (4200242323412287322188110526355107346504345925130212794127882341847400115436557966109853515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21f081ecd17daa0c
  have hBridge3 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2303177635 : Int) * (-2303177635 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5304627218364193225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F01AtanDown ^ 2) = (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanDown) := pow_two q11EdgeS005G020082F01AtanDown
  have hBridge10 : (q11EdgeS005G020082F01AtanDown ^ 2) = N3.frac (5304627218364193225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4200242323412287322188110526355107346504345925130212794127882341847400115436557966109853515625 : Int) * (5304627218364193225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (22280719752498077762460400338589910792828424589477727200851375985694993587379064445167262865554351537383056640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F01AtanP5 * (q11EdgeS005G020082F01AtanDown ^ 2)) = N3.frac (22280719752498077762460400338589910792828424589477727200851375985694993587379064445167262865554351537383056640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22280719752498077762460400338589910792828424589477727200851375985694993587379064445167262865554351537383056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (22280719752498077762460400338589910792828424589477727200851375985694993587379064445167262865554351537383056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F01AtanP5 * (q11EdgeS005G020082F01AtanDown ^ 2)) = q11EdgeS005G020082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F01AtanDown ^ 2) 5 q11EdgeS005G020082F01AtanP5 q11EdgeS005G020082F01AtanP6 q11EdgeS005G020082F01AtanP5_exact hBridge19
def q11EdgeS005G020082F01AtanSeries : QI := ⟨((-1437628806450027162863650931294491734463630707611391165012060471861181234001468070228512591395533555919471755036912966639495566624033702772053771890594765 : Rat) / (819 * 2 ^ 507)), ((-1437628806137928522396268407178952602876799379442336096914149437840692679641387586288679671509305086589439976638718469357610525464301794769157833698962483 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS005G020082F01AtanShifted : QI := ⟨((75180944991202416703532648479420504691769805845998173634451006978926008115814576870725484852993997815472419140996778091628087526729436132103648483888142505665993784571599 : Rat) / (390529632568359375 * 2 ^ 507)), ((15036188998270247386499160712455384991784905042649616983056953834615698899695202293227746851773928815744511556157739529638133412064159653537785036746295582920743630743613 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS005G020082F01AtanPositive : QI := ⟨((36369557136452091325266128323112349509567706849067194446914153957182545849471837951375870752318505824451415348134370498793660833895828129237214457169309317965897259997123 : Rat) / (78105926513671875 * 2 ^ 507)), ((181847785682409276856111944558484983058993742614570076540815124581294851269237792208271220592778059559228345203954652026332451145178801029499787991155909872580283198458161 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G020082F01AtanValue : QI := ⟨((1221929217211 : Rat) / 1099511627776), ((1221929217213 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_501291171a3f2062 : q11EdgeS005G020082F01AtanSeries.lo = N3.frac (-1437628806450027162863650931294491734463630707611391165012060471861181234001468070228512591395533555919471755036912966639495566624033702772053771890594765) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4edadd823070c855 : q11EdgeS005G020082F01AtanSeries.hi = N3.frac (-1437628806137928522396268407178952602876799379442336096914149437840692679641387586288679671509305086589439976638718469357610525464301794769157833698962483) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanSeries_exact : atser q11EdgeS005G020082F01AtanRatio = q11EdgeS005G020082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082F01AtanRatio q11EdgeS005G020082F01AtanDown q11EdgeS005G020082F01AtanUp q11EdgeS005G020082F01AtanH0 q11EdgeS005G020082F01AtanP6 q11EdgeS005G020082F01AtanSeries
    q11EdgeS005G020082F01AtanDown_exact q11EdgeS005G020082F01AtanUp_exact q11EdgeS005G020082F01AtanH0_exact q11EdgeS005G020082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F01AtanDown = N3.frac (-2303177635) (549755813888) := by simp only [q11EdgeS005G020082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082F01AtanUp = N3.frac (-4606355269) (1099511627776) := by simp only [q11EdgeS005G020082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082F01AtanH0 = N3.frac (158867959529141376173050106245382007867625404222241874211520808104044498576435116611364609672231532615071129331744271387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d873c2ef115eadb
  have hBridge7 : q11EdgeS005G020082F01AtanP6 = N3.frac (22280719752498077762460400338589910792828424589477727200851375985694993587379064445167262865554351537383056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_30db80272dc96f3f
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2303177635 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-2303177635 : Int) * (158867959529141376173050106245382007867625404222241874211520808104044498576435116611364609672231532615071129331744271387 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (-365901131305603548354890894438737662552108871562502054244457984562362042166034698607911955827588346460804889011065901397908829745 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanH0) = N3.frac (-365901131305603548354890894438737662552108871562502054244457984562362042166034698607911955827588346460804889011065901397908829745) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G020082F01AtanDown) = N3.frac (2303177635) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2303177635) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2303177635 : Int) * (22280719752498077762460400338589910792828424589477727200851375985694993587379064445167262865554351537383056640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (51316455425656308082989636632986709974687545906769157619632042129228789161919879497332923666110794337828522482625732421875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G020082F01AtanDown) * q11EdgeS005G020082F01AtanP6) = N3.frac (51316455425656308082989636632986709974687545906769157619632042129228789161919879497332923666110794337828522482625732421875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (51316455425656308082989636632986709974687545906769157619632042129228789161919879497332923666110794337828522482625732421875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (51316455425656308082989636632986709974687545906769157619632042129228789161919879497332923666110794337828522482625732421875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G020082F01AtanDown) * q11EdgeS005G020082F01AtanP6) / (13 : Rat)) = N3.frac (51316455425656308082989636632986709974687545906769157619632042129228789161919879497332923666110794337828522482625732421875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt33 : ((-365901131305603548354890894438737662552108871562502054244457984562362042166034698607911955827588346460804889011065901397908829745 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (51316455425656308082989636632986709974687545906769157619632042129228789161919879497332923666110794337828522482625732421875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-1437628806450027162863650931294491734463630707611391165012060471861181234001468070228512591395533555919471755036912966639495566624033702772053771890594765 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanH0) - (((-q11EdgeS005G020082F01AtanDown) * q11EdgeS005G020082F01AtanP6) / (13 : Rat))) = N3.frac (-1437628806450027162863650931294491734463630707611391165012060471861181234001468070228512591395533555919471755036912966639495566624033702772053771890594765) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt38 : ((-365901131305603548354890894438737662552108871562502054244457984562362042166034698607911955827588346460804889011065901397908829745 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (51316455425656308082989636632986709974687545906769157619632042129228789161919879497332923666110794337828522482625732421875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-1437628806450027162863650931288025861079998012792934470796304146404370603217215156368438954087250728485069850220249018257565606537467308939242929605438515 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanH0) + (((-q11EdgeS005G020082F01AtanDown) * q11EdgeS005G020082F01AtanP6) / (13 : Rat))) = N3.frac (-1437628806450027162863650931288025861079998012792934470796304146404370603217215156368438954087250728485069850220249018257565606537467308939242929605438515) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-4606355269 : Int) * 549755813888 - (-2303177635 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G020082F01AtanUp - q11EdgeS005G020082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt48 : ((-1437628806450027162863650931288025861079998012792934470796304146404370603217215156368438954087250728485069850220249018257565606537467308939242929605438515 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (-1437628806137928522396268407178952602876799379442336096914149437840692679641387586288679671509305086589439976638718469357610525464301794769157833698962483 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanH0) + (((-q11EdgeS005G020082F01AtanDown) * q11EdgeS005G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G020082F01AtanUp - q11EdgeS005G020082F01AtanDown)) = N3.frac (-1437628806137928522396268407178952602876799379442336096914149437840692679641387586288679671509305086589439976638718469357610525464301794769157833698962483) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G020082F01AtanSeries.lo = N3.frac (-1437628806450027162863650931294491734463630707611391165012060471861181234001468070228512591395533555919471755036912966639495566624033702772053771890594765) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_501291171a3f2062
  have hBridge53 : q11EdgeS005G020082F01AtanSeries.hi = N3.frac (-1437628806137928522396268407178952602876799379442336096914149437840692679641387586288679671509305086589439976638718469357610525464301794769157833698962483) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4edadd823070c855
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt56 : (-1437628806450027162863650931294491734463630707611391165012060471861181234001468070228512591395533555919471755036912966639495566624033702772053771890594765 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (-1437628806450027162863650931294491734463630707611391165012060471861181234001468070228512591395533555919471755036912966639495566624033702772053771890594765 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanH0) - (((-q11EdgeS005G020082F01AtanDown) * q11EdgeS005G020082F01AtanP6) / (13 : Rat))) = q11EdgeS005G020082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt60 : (-1437628806137928522396268407178952602876799379442336096914149437840692679641387586288679671509305086589439976638718469357610525464301794769157833698962483 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (-1437628806137928522396268407178952602876799379442336096914149437840692679641387586288679671509305086589439976638718469357610525464301794769157833698962483 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G020082F01AtanDown * q11EdgeS005G020082F01AtanH0) + (((-q11EdgeS005G020082F01AtanDown) * q11EdgeS005G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G020082F01AtanUp - q11EdgeS005G020082F01AtanDown)) = q11EdgeS005G020082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8f695fcaf4610d9f : q11EdgeS005G020082F01AtanShifted.lo = N3.frac (75180944991202416703532648479420504691769805845998173634451006978926008115814576870725484852993997815472419140996778091628087526729436132103648483888142505665993784571599) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e1d7564788b7ceb : q11EdgeS005G020082F01AtanShifted.hi = N3.frac (15036188998270247386499160712455384991784905042649616983056953834615698899695202293227746851773928815744511556157739529638133412064159653537785036746295582920743630743613) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanShifted_exact : atanS q11EdgeS005G020082F01AtanReduced = q11EdgeS005G020082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082F01AtanReduced q11EdgeS005G020082F01AtanRatio q11EdgeS005G020082F01AtanIndex q11EdgeS005G020082F01AtanSeries q11EdgeS005G020082F01AtanShifted
    q11EdgeS005G020082F01AtanIndex_exact q11EdgeS005G020082F01AtanRatio_exact q11EdgeS005G020082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082F01AtanSeries.lo = N3.frac (-1437628806450027162863650931294491734463630707611391165012060471861181234001468070228512591395533555919471755036912966639495566624033702772053771890594765) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_501291171a3f2062
  have hBridge9 : q11EdgeS005G020082F01AtanSeries.hi = N3.frac (-1437628806137928522396268407178952602876799379442336096914149437840692679641387586288679671509305086589439976638718469357610525464301794769157833698962483) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4edadd823070c855
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (-1437628806450027162863650931294491734463630707611391165012060471861181234001468070228512591395533555919471755036912966639495566624033702772053771890594765 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (75180944991202416703532648479420504691769805845998173634451006978926008115814576870725484852993997815472419140996778091628087526729436132103648483888142505665993784571599 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G020082F01AtanSeries.lo) = N3.frac (75180944991202416703532648479420504691769805845998173634451006978926008115814576870725484852993997815472419140996778091628087526729436132103648483888142505665993784571599) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (-1437628806137928522396268407178952602876799379442336096914149437840692679641387586288679671509305086589439976638718469357610525464301794769157833698962483 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (15036188998270247386499160712455384991784905042649616983056953834615698899695202293227746851773928815744511556157739529638133412064159653537785036746295582920743630743613 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G020082F01AtanSeries.hi) = N3.frac (15036188998270247386499160712455384991784905042649616983056953834615698899695202293227746851773928815744511556157739529638133412064159653537785036746295582920743630743613) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082F01AtanShifted.lo = N3.frac (75180944991202416703532648479420504691769805845998173634451006978926008115814576870725484852993997815472419140996778091628087526729436132103648483888142505665993784571599) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f695fcaf4610d9f
  have hBridge21 : q11EdgeS005G020082F01AtanShifted.hi = N3.frac (15036188998270247386499160712455384991784905042649616983056953834615698899695202293227746851773928815744511556157739529638133412064159653537785036746295582920743630743613) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e1d7564788b7ceb
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (75180944991202416703532648479420504691769805845998173634451006978926008115814576870725484852993997815472419140996778091628087526729436132103648483888142505665993784571599 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (75180944991202416703532648479420504691769805845998173634451006978926008115814576870725484852993997815472419140996778091628087526729436132103648483888142505665993784571599 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G020082F01AtanSeries.lo) = q11EdgeS005G020082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (15036188998270247386499160712455384991784905042649616983056953834615698899695202293227746851773928815744511556157739529638133412064159653537785036746295582920743630743613 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (15036188998270247386499160712455384991784905042649616983056953834615698899695202293227746851773928815744511556157739529638133412064159653537785036746295582920743630743613 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G020082F01AtanSeries.hi) = q11EdgeS005G020082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5927800b874b758a : q11EdgeS005G020082F01AtanPositive.lo = N3.frac (36369557136452091325266128323112349509567706849067194446914153957182545849471837951375870752318505824451415348134370498793660833895828129237214457169309317965897259997123) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb17ac67734472e4 : q11EdgeS005G020082F01AtanPositive.hi = N3.frac (181847785682409276856111944558484983058993742614570076540815124581294851269237792208271220592778059559228345203954652026332451145178801029499787991155909872580283198458161) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F01AtanPositive_exact : atanP q11EdgeS005G020082F01AtanMagnitude = q11EdgeS005G020082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082F01AtanMagnitude q11EdgeS005G020082F01AtanReduced q11EdgeS005G020082F01AtanShifted q11EdgeS005G020082F01AtanPositive
    q11EdgeS005G020082F01AtanReduced_exact q11EdgeS005G020082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F01AtanMagnitude = N3.frac (44603510747718311640101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 22068663097650000000000 < (44603510747718311640101 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G020082F01AtanShifted.lo = N3.frac (75180944991202416703532648479420504691769805845998173634451006978926008115814576870725484852993997815472419140996778091628087526729436132103648483888142505665993784571599) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f695fcaf4610d9f
  have hBridge24 : q11EdgeS005G020082F01AtanShifted.hi = N3.frac (15036188998270247386499160712455384991784905042649616983056953834615698899695202293227746851773928815744511556157739529638133412064159653537785036746295582920743630743613) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e1d7564788b7ceb
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) - (15036188998270247386499160712455384991784905042649616983056953834615698899695202293227746851773928815744511556157739529638133412064159653537785036746295582920743630743613 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (36369557136452091325266128323112349509567706849067194446914153957182545849471837951375870752318505824451415348134370498793660833895828129237214457169309317965897259997123 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082F01AtanShifted.hi) = N3.frac (36369557136452091325266128323112349509567706849067194446914153957182545849471837951375870752318505824451415348134370498793660833895828129237214457169309317965897259997123) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (75180944991202416703532648479420504691769805845998173634451006978926008115814576870725484852993997815472419140996778091628087526729436132103648483888142505665993784571599 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (181847785682409276856111944558484983058993742614570076540815124581294851269237792208271220592778059559228345203954652026332451145178801029499787991155909872580283198458161 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082F01AtanShifted.lo) = N3.frac (181847785682409276856111944558484983058993742614570076540815124581294851269237792208271220592778059559228345203954652026332451145178801029499787991155909872580283198458161) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G020082F01AtanPositive.lo = N3.frac (36369557136452091325266128323112349509567706849067194446914153957182545849471837951375870752318505824451415348134370498793660833895828129237214457169309317965897259997123) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5927800b874b758a
  have hBridge46 : q11EdgeS005G020082F01AtanPositive.hi = N3.frac (181847785682409276856111944558484983058993742614570076540815124581294851269237792208271220592778059559228345203954652026332451145178801029499787991155909872580283198458161) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb17ac67734472e4
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (36369557136452091325266128323112349509567706849067194446914153957182545849471837951375870752318505824451415348134370498793660833895828129237214457169309317965897259997123 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (36369557136452091325266128323112349509567706849067194446914153957182545849471837951375870752318505824451415348134370498793660833895828129237214457169309317965897259997123 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G020082F01AtanShifted.hi) = q11EdgeS005G020082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (181847785682409276856111944558484983058993742614570076540815124581294851269237792208271220592778059559228345203954652026332451145178801029499787991155909872580283198458161 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (181847785682409276856111944558484983058993742614570076540815124581294851269237792208271220592778059559228345203954652026332451145178801029499787991155909872580283198458161 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G020082F01AtanShifted.lo) = q11EdgeS005G020082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G020082F01AtanValue_exact : atanI q11EdgeS005G020082F01AtanArgument = q11EdgeS005G020082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082F01AtanArgument q11EdgeS005G020082F01AtanMagnitude q11EdgeS005G020082F01AtanPositive q11EdgeS005G020082F01AtanValue
    q11EdgeS005G020082F01AtanMagnitude_exact q11EdgeS005G020082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F01AtanArgument = N3.frac (44603510747718311640101) (22068663097650000000000) := by simp only [q11EdgeS005G020082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (22068663097650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 22068663097650000000000 ≤ (44603510747718311640101 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G020082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082F01AtanPositive.lo = N3.frac (36369557136452091325266128323112349509567706849067194446914153957182545849471837951375870752318505824451415348134370498793660833895828129237214457169309317965897259997123) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5927800b874b758a
  have hBridge10 : q11EdgeS005G020082F01AtanPositive.hi = N3.frac (181847785682409276856111944558484983058993742614570076540815124581294851269237792208271220592778059559228345203954652026332451145178801029499787991155909872580283198458161) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb17ac67734472e4
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1221929217211 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (36369557136452091325266128323112349509567706849067194446914153957182545849471837951375870752318505824451415348134370498793660833895828129237214457169309317965897259997123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20743588111590217112172318372974680175176806192828194061925719210492115942268700542407335900155519565633938536313753744347937916562505110836490739812857595814998806888448 rfl
  have hInt13 : (36369557136452091325266128323112349509567706849067194446914153957182545849471837951375870752318505824451415348134370498793660833895828129237214457169309317965897259997123 : Int) * 1099511627776 < ((1221929217211 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11982326291082392647847241706393040841246897856357231506760995028652581070126666406437857039479679466428759148018176164789622302078609841686410433230342404185001193111551 rfl
  have hBridge14 : (rdn q11EdgeS005G020082F01AtanPositive.lo) = N3.frac (1221929217211) 1099511627776 := root129_rdn_cert (1221929217211 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1221929217213 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (181847785682409276856111944558484983058993742614570076540815124581294851269237792208271220592778059559228345203954652026332451145178801029499787991155909872580283198458161 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 103717941637426788024469688150905356030813974890315584747663417061535561443222084372036285414873562075421206711903954009292993037250614803161896505303928779796254541479935 rfl
  have hInt17 : (181847785682409276856111944558484983058993742614570076540815124581294851269237792208271220592778059559228345203954652026332451145178801029499787991155909872580283198458161 : Int) * 1099511627776 ≤ (1221929217213 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59911630375936260775628112245933249051304545355611543095770154134187923618754750372189679283302433084892281709755695536394808055954959959452609359912071220203745458520064 rfl
  have hBridge18 : (rup q11EdgeS005G020082F01AtanPositive.hi) = N3.frac (1221929217213) 1099511627776 := root129_rup_cert (1221929217213 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G020082F01AtanValue.lo = N3.frac (1221929217211) (1099511627776) := by simp only [q11EdgeS005G020082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G020082F01AtanValue.hi = N3.frac (1221929217213) (1099511627776) := by simp only [q11EdgeS005G020082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1221929217211 : Int) * 1099511627776 = (1221929217211 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G020082F01AtanPositive.lo) = q11EdgeS005G020082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1221929217213 : Int) * 1099511627776 = (1221929217213 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G020082F01AtanPositive.hi) = q11EdgeS005G020082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G020082F01 : EV := ⟨⟨((617871671639 : Rat) / 1099511627776), ((154467917911 : Rat) / 274877906944)⟩, ⟨((1642991310575 : Rat) / 2199023255552), ((1642991310577 : Rat) / 2199023255552)⟩, ⟨((1221929217211 : Rat) / 1099511627776), ((1221929217213 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G020082F01AtU_exact : edge q11EdgeS005G020082F01U q11EdgeS005G020082Y = q11EdgeS005G020082F01 := by
  refine q11Edge082_exact q11EdgeS005G020082F01U q11EdgeS005G020082Y q11EdgeS005G020082F01LogArgument q11EdgeS005G020082F01AtanArgument q11EdgeS005G020082F01LogValue q11EdgeS005G020082F01AtanValue q11EdgeS005G020082F01
    q11EdgeS005G020082F01LogArgument_exact q11EdgeS005G020082F01AtanArgument_exact q11EdgeS005G020082F01LogValue_exact q11EdgeS005G020082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F01U = N3.frac (44603510747718311640101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 23574241182188703245000 ≤ (44603510747718311640101 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G020082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082F01LogValue.lo = N3.frac (1642991310575) (1099511627776) := by simp only [q11EdgeS005G020082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082F01LogValue.hi = N3.frac (1642991310577) (1099511627776) := by simp only [q11EdgeS005G020082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1642991310575 : Int) * (2199023255552 : Int) = (1642991310575 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.lo) = N3.frac (1642991310575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1642991310577 : Int) * (2199023255552 : Int) = (1642991310577 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.hi) = N3.frac (1642991310577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082F01AtanValue.lo = N3.frac (1221929217211) (1099511627776) := by simp only [q11EdgeS005G020082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082F01AtanValue.hi = N3.frac (1221929217213) (1099511627776) := by simp only [q11EdgeS005G020082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1642991310575 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-556031944977 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.lo) - (1 : Rat)) = N3.frac (-556031944977) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (44603510747718311640101 : Int) * (-556031944977 : Int) * (51840304591624631366617126666240000 : Int) = (-24800976833856336386163977858722677 : Int) * 23574241182188703245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.lo) - (1 : Rat))) = N3.frac (-24800976833856336386163977858722677) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (1221929217211 : Int) * (40500237962206743255169630208 : Int) = (42134912849694917115084609375 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082F01AtanValue.lo) = N3.frac (42134912849694917115084609375) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-24800976833856336386163977858722677 : Int) * 40500237962206743255169630208 + (42134912849694917115084609375 : Int) * 51840304591624631366617126666240000) * (51840304591624631366617126666240000 : Int) = (29131711613753157521144322141277323 : Int) * 51840304591624631366617126666240000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F01AtanValue.lo)) = N3.frac (29131711613753157521144322141277323) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1642991310577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-556031944975 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.hi) - (1 : Rat)) = N3.frac (-556031944975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2073612183664985254664685066649600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (44603510747718311640101 : Int) * (-556031944975 : Int) * (2073612183664985254664685066649600 : Int) = (-992039073350685174586741649417699 : Int) * 23574241182188703245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.hi) - (1 : Rat))) = N3.frac (-992039073350685174586741649417699) (2073612183664985254664685066649600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (1221929217213 : Int) * (40500237962206743255169630208 : Int) = (42134912849763881687264765625 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082F01AtanValue.hi) = N3.frac (42134912849763881687264765625) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2073612183664985254664685066649600 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2073612183664985254664685066649600 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-992039073350685174586741649417699 : Int) * 40500237962206743255169630208 + (42134912849763881687264765625 : Int) * 2073612183664985254664685066649600) * (2073612183664985254664685066649600 : Int) = (1165268464557225567801214350582301 : Int) * 2073612183664985254664685066649600 * 40500237962206743255169630208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F01AtanValue.hi)) = N3.frac (1165268464557225567801214350582301) (2073612183664985254664685066649600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (51840304591624631366617126666240000 : Nat) := by decide +kernel
  have hInt79 : (617871671639 : Int) * 51840304591624631366617126666240000 ≤ (29131711613753157521144322141277323 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (29131711613753157521144322141277323 : Int) * 1099511627776 < ((617871671639 : Int)+1) * 51840304591624631366617126666240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F01AtanValue.lo))) = N3.frac (617871671639) 1099511627776 := root129_rdn_cert (617871671639 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2073612183664985254664685066649600 : Nat) := by decide +kernel
  have hInt83 : ((617871671644 : Int)-1) * 2073612183664985254664685066649600 < (1165268464557225567801214350582301 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1165268464557225567801214350582301 : Int) * 1099511627776 ≤ (617871671644 : Int) * 2073612183664985254664685066649600 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F01AtanValue.hi))) = N3.frac (617871671644) 1099511627776 := root129_rup_cert (617871671644 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082F01.g.lo = N3.frac (617871671639) (1099511627776) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (617871671639 : Int) * 1099511627776 = (617871671639 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F01AtanValue.lo))) = q11EdgeS005G020082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082F01.g.hi = N3.frac (154467917911) (274877906944) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (617871671644 : Int) * 274877906944 = (154467917911 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F01AtanValue.hi))) = q11EdgeS005G020082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082F01.l.lo = N3.frac (1642991310575) (2199023255552) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1642991310575 : Int) * 2199023255552 = (1642991310575 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.lo) = q11EdgeS005G020082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082F01.l.hi = N3.frac (1642991310577) (2199023255552) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1642991310577 : Int) * 2199023255552 = (1642991310577 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F01LogValue.hi) = q11EdgeS005G020082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082F01.a.lo = N3.frac (1221929217211) (1099511627776) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1221929217211 : Int) * 1099511627776 = (1221929217211 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082F01AtanValue.lo = q11EdgeS005G020082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082F01.a.hi = N3.frac (1221929217213) (1099511627776) := by simp only [q11EdgeS005G020082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1221929217213 : Int) * 1099511627776 = (1221929217213 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082F01AtanValue.hi = q11EdgeS005G020082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082F01_exact : edge (q11EdgeS005G020082X + frequencyEdge 1) q11EdgeS005G020082Y = q11EdgeS005G020082F01 := by
  rw [q11EdgeS005G020082F01U_exact]
  exact q11EdgeS005G020082F01AtU_exact

end Li2Lean.P0.Q11Data
end
