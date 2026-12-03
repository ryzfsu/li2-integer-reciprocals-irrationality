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

def q11EdgeS005G020082F00U : Rat := ((21029269565529608395101 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082F00LogArgument : Rat := ((929256069377288738069734893854291456920800201 : Rat) / 555744847316001828742947680094673530025000000)
def q11EdgeS005G020082F00AtanArgument : Rat := ((7009756521843202798367 : Rat) / 7356221032550000000000)
theorem q11EdgeS005G020082F00U_exact : q11EdgeS005G020082X + frequencyEdge 0 = q11EdgeS005G020082F00U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 2 + (1 : Int) * 23574241182188703245000) * (23574241182188703245000 : Int) = (21029269565529608395101 : Int) * 23574241182188703245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X + frequencyEdge 0) = N3.frac (21029269565529608395101) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082F00U = N3.frac (21029269565529608395101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21029269565529608395101 : Int) * 23574241182188703245000 = (21029269565529608395101 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X + frequencyEdge 0) = q11EdgeS005G020082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082F00LogArgument_exact : q11EdgeS005G020082F00U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082F00LogArgument := by
  have hBridge1 : q11EdgeS005G020082F00U = N3.frac (21029269565529608395101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21029269565529608395101 : Int) * (21029269565529608395101 : Int) * (555744847316001828742947680094673530025000000 : Int) = (442230178459709844634212393854291456920800201 : Int) * 23574241182188703245000 * 23574241182188703245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F00U * q11EdgeS005G020082F00U) = N3.frac (442230178459709844634212393854291456920800201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00U ^ 2) = (q11EdgeS005G020082F00U * q11EdgeS005G020082F00U) := pow_two q11EdgeS005G020082F00U
  have hBridge8 : (q11EdgeS005G020082F00U ^ 2) = N3.frac (442230178459709844634212393854291456920800201) (555744847316001828742947680094673530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((442230178459709844634212393854291456920800201 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 555744847316001828742947680094673530025000000) * (555744847316001828742947680094673530025000000 : Int) = (929256069377288738069734893854291456920800201 : Int) * 555744847316001828742947680094673530025000000 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082F00U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (929256069377288738069734893854291456920800201) (555744847316001828742947680094673530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082F00LogArgument = N3.frac (929256069377288738069734893854291456920800201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (929256069377288738069734893854291456920800201 : Int) * 555744847316001828742947680094673530025000000 = (929256069377288738069734893854291456920800201 : Int) * 555744847316001828742947680094673530025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082F00U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082F00AtanArgument_exact : q11EdgeS005G020082F00U / q11EdgeS005G020082Y = q11EdgeS005G020082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G020082F00U = N3.frac (21029269565529608395101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21029269565529608395101 : Int) * 4714848236437740649 * (7356221032550000000000 : Int) = (7009756521843202798367 : Int) * 23574241182188703245000 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F00U / q11EdgeS005G020082Y) = N3.frac (7009756521843202798367) (7356221032550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082F00AtanArgument = N3.frac (7009756521843202798367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7009756521843202798367 : Int) * 7356221032550000000000 = (7009756521843202798367 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082F00U / q11EdgeS005G020082Y) = q11EdgeS005G020082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082F00LogK : Int := 1
def q11EdgeS005G020082F00LogDown : Rat := ((919241859277 : Rat) / 1099511627776)
def q11EdgeS005G020082F00LogUp : Rat := ((459620929639 : Rat) / 549755813888)
def q11EdgeS005G020082F00LogY : Rat := ((-180269768499 : Rat) / 2018753487053)
theorem q11EdgeS005G020082F00LogK_exact : logRed q11EdgeS005G020082F00LogArgument = q11EdgeS005G020082F00LogK := by
  have hBridge1 : q11EdgeS005G020082F00LogArgument = N3.frac (929256069377288738069734893854291456920800201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (555744847316001828742947680094673530025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (143491367838086737449758856239252934616239801 : Int) * 929256069377288738069734893854291456920800201 + (-239930653627765732394213568066245537140362905 : Int) * 555744847316001828742947680094673530025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082F00LogArgument.num = (929256069377288738069734893854291456920800201 : Int) ∧ q11EdgeS005G020082F00LogArgument.den = (555744847316001828742947680094673530025000000 : Nat) := N3.canonical hInt2 (143491367838086737449758856239252934616239801) (-239930653627765732394213568066245537140362905) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 929256069377288738069734893854291456920800201 := by decide +kernel
  have hInt6 : (929256069377288738069734893854291456920800201 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 929256069377288738069734893854291456920800201 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 555744847316001828742947680094673530025000000 := by decide +kernel
  have hInt9 : (555744847316001828742947680094673530025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 555744847316001828742947680094673530025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1111489694632003657485895360189347060050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (929256069377288738069734893854291456920800201 : Int) * 1 * (1111489694632003657485895360189347060050000000 : Int) = (929256069377288738069734893854291456920800201 : Int) * 555744847316001828742947680094673530025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F00LogArgument / pow2z (1 : Int)) = N3.frac (929256069377288738069734893854291456920800201) (1111489694632003657485895360189347060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1111489694632003657485895360189347060050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (929256069377288738069734893854291456920800201 : Int) * 3 ≤ (4 : Int) * 1111489694632003657485895360189347060050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082F00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1111489694632003657485895360189347060050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1111489694632003657485895360189347060050000000 ≤ (929256069377288738069734893854291456920800201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082F00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 148 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082F00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 929256069377288738069734893854291456920800201 : Int) - (Nat.log2 555744847316001828742947680094673530025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082F00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G020082F00LogDown_exact : rdn (q11EdgeS005G020082F00LogArgument / pow2z q11EdgeS005G020082F00LogK) = q11EdgeS005G020082F00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G020082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F00LogArgument = N3.frac (929256069377288738069734893854291456920800201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1111489694632003657485895360189347060050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (929256069377288738069734893854291456920800201 : Int) * 1 * (1111489694632003657485895360189347060050000000 : Int) = (929256069377288738069734893854291456920800201 : Int) * 555744847316001828742947680094673530025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F00LogArgument / pow2z q11EdgeS005G020082F00LogK) = N3.frac (929256069377288738069734893854291456920800201) (1111489694632003657485895360189347060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1111489694632003657485895360189347060050000000 : Nat) := by decide +kernel
  have hInt17 : (919241859277 : Int) * 1111489694632003657485895360189347060050000000 ≤ (929256069377288738069734893854291456920800201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (929256069377288738069734893854291456920800201 : Int) * 1099511627776 < ((919241859277 : Int)+1) * 1111489694632003657485895360189347060050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082F00LogArgument / pow2z q11EdgeS005G020082F00LogK)) = N3.frac (919241859277) 1099511627776 := root129_rdn_cert (919241859277 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082F00LogDown = N3.frac (919241859277) (1099511627776) := by simp only [q11EdgeS005G020082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (919241859277 : Int) * 1099511627776 = (919241859277 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082F00LogArgument / pow2z q11EdgeS005G020082F00LogK)) = q11EdgeS005G020082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082F00LogUp_exact : rup (q11EdgeS005G020082F00LogArgument / pow2z q11EdgeS005G020082F00LogK) = q11EdgeS005G020082F00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G020082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F00LogArgument = N3.frac (929256069377288738069734893854291456920800201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (555744847316001828742947680094673530025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1111489694632003657485895360189347060050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (929256069377288738069734893854291456920800201 : Int) * 1 * (1111489694632003657485895360189347060050000000 : Int) = (929256069377288738069734893854291456920800201 : Int) * 555744847316001828742947680094673530025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F00LogArgument / pow2z q11EdgeS005G020082F00LogK) = N3.frac (929256069377288738069734893854291456920800201) (1111489694632003657485895360189347060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1111489694632003657485895360189347060050000000 : Nat) := by decide +kernel
  have hInt17 : ((919241859278 : Int)-1) * 1111489694632003657485895360189347060050000000 < (929256069377288738069734893854291456920800201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (929256069377288738069734893854291456920800201 : Int) * 1099511627776 ≤ (919241859278 : Int) * 1111489694632003657485895360189347060050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082F00LogArgument / pow2z q11EdgeS005G020082F00LogK)) = N3.frac (919241859278) 1099511627776 := root129_rup_cert (919241859278 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082F00LogUp = N3.frac (459620929639) (549755813888) := by simp only [q11EdgeS005G020082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (919241859278 : Int) * 549755813888 = (459620929639 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082F00LogArgument / pow2z q11EdgeS005G020082F00LogK)) = q11EdgeS005G020082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082F00LogY_exact : logCoordinate q11EdgeS005G020082F00LogDown = q11EdgeS005G020082F00LogY := by
  have hBridge1 : q11EdgeS005G020082F00LogDown = N3.frac (919241859277) (1099511627776) := by simp only [q11EdgeS005G020082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((919241859277 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-180269768499 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082F00LogDown - (1 : Rat)) = N3.frac (-180269768499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((919241859277 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2018753487053 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082F00LogDown + (1 : Rat)) = N3.frac (2018753487053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-180269768499 : Int) * 1099511627776 * (2018753487053 : Int) = (-180269768499 : Int) * 1099511627776 * (2018753487053 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082F00LogDown - (1 : Rat)) / (q11EdgeS005G020082F00LogDown + (1 : Rat))) = N3.frac (-180269768499) (2018753487053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082F00LogDown = ((q11EdgeS005G020082F00LogDown - (1 : Rat)) / (q11EdgeS005G020082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082F00LogDown = N3.frac (-180269768499) (2018753487053) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-180269768499 : Int) * 2018753487053 = (-180269768499 : Int) * 2018753487053 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082F00LogDown = q11EdgeS005G020082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082F00LogH0 : Rat := ((433962296775642089074532620878665494959759743140237063433677904130105295418054235764102037090914272108062599251207622738882668 : Rat) / 432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865)
def q11EdgeS005G020082F00LogH1 : Rat := ((106711640923046852382283135425081113478245630352574107189827756720930627645907477219870940280342409409 : Rat) / 318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955)
def q11EdgeS005G020082F00LogH2 : Rat := ((5241703299206537086242579315196132096507713270140904700815021179320626067808 : Rat) / 26059163370928798935789172854469098418600413609762764049786847280865004244665)
def q11EdgeS005G020082F00LogH3 : Rat := ((183835128762842990833106911655766049479149988468775 : Rat) / 1278862593610615212030729505756758885561584012059037)
def q11EdgeS005G020082F00LogH4 : Rat := ((45121496761287264899289908 : Rat) / 403461198507376056823856091)
def q11EdgeS005G020082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082F00LogP1 : Rat := ((32497189434683052713001 : Rat) / 4075365641488647038624809)
def q11EdgeS005G020082F00LogP2 : Rat := ((1056067321153675827172068824271606026474426001 : Rat) / 16608605111826171584814668905931933578721870286481)
def q11EdgeS005G020082F00LogP3 : Rat := ((34319219791309268429863081727033592513824053724986851545127265139001 : Rat) / 67686138625789088144906942479140515372988087298085101428017785145103907129)
def q11EdgeS005G020082F00LogP4 : Rat := ((1115278186808701079231747718409289072263925421537122097315260183751412245750444082424852001 : Rat) / 275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361)
def q11EdgeS005G020082F00LogP5 : Rat := ((36243406509092192682524868154406038062497156361069696859924256814572268122089138748409740509611798655988953565001 : Rat) / 1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049)
def q11EdgeS005G020082F00LogP6 : Rat := ((1177808847084193786118872786615033431745901293422324393979189897773440323135132431673151977309695105554604374002559749628694943851278001 : Rat) / 4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641)
theorem q11EdgeS005G020082F00LogH6_exact : hsum (q11EdgeS005G020082F00LogY ^ 2) 6 0 = q11EdgeS005G020082F00LogH6 := by
  have hBridge1 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge8 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082F00LogH5_exact : hsum (q11EdgeS005G020082F00LogY ^ 2) 5 1 = q11EdgeS005G020082F00LogH5 := by
  have hBridge1 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge8 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32497189434683052713001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4075365641488647038624809 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH6)) = q11EdgeS005G020082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 5 0 q11EdgeS005G020082F00LogH6 q11EdgeS005G020082F00LogH5 q11EdgeS005G020082F00LogH6_exact hBridge32
theorem q11EdgeS005G020082F00LogH4_exact : hsum (q11EdgeS005G020082F00LogY ^ 2) 4 2 = q11EdgeS005G020082F00LogH4 := by
  have hBridge1 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge8 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F00LogH4 = N3.frac (45121496761287264899289908) (403461198507376056823856091) := by simp only [q11EdgeS005G020082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44829022056375117424872899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32497189434683052713001 : Int) * (1 : Int) * (44829022056375117424872899 : Int) = (32497189434683052713001 : Int) * 4075365641488647038624809 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH5) = N3.frac (32497189434683052713001) (44829022056375117424872899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44829022056375117424872899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (403461198507376056823856091 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44829022056375117424872899 + (32497189434683052713001 : Int) * 9) * (403461198507376056823856091 : Int) = (45121496761287264899289908 : Int) * 9 * 44829022056375117424872899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH5)) = N3.frac (45121496761287264899289908) (403461198507376056823856091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403461198507376056823856091 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (403461198507376056823856091 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45121496761287264899289908 : Int) * 403461198507376056823856091 = (45121496761287264899289908 : Int) * 403461198507376056823856091 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH5)) = q11EdgeS005G020082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 4 1 q11EdgeS005G020082F00LogH5 q11EdgeS005G020082F00LogH4 q11EdgeS005G020082F00LogH5_exact hBridge32
theorem q11EdgeS005G020082F00LogH3_exact : hsum (q11EdgeS005G020082F00LogY ^ 2) 3 3 = q11EdgeS005G020082F00LogH3 := by
  have hBridge1 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge8 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F00LogH3 = N3.frac (183835128762842990833106911655766049479149988468775) (1278862593610615212030729505756758885561584012059037) := by simp only [q11EdgeS005G020082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F00LogH4 = N3.frac (45121496761287264899289908) (403461198507376056823856091) := by simp only [q11EdgeS005G020082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (403461198507376056823856091 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (182694656230087887432961357965251269365940573151291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32497189434683052713001 : Int) * (45121496761287264899289908 : Int) * (182694656230087887432961357965251269365940573151291 : Int) = (162924647536443342877936241502111444744202188212 : Int) * 4075365641488647038624809 * 403461198507376056823856091 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH4) = N3.frac (162924647536443342877936241502111444744202188212) (182694656230087887432961357965251269365940573151291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (182694656230087887432961357965251269365940573151291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1278862593610615212030729505756758885561584012059037 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 182694656230087887432961357965251269365940573151291 + (162924647536443342877936241502111444744202188212 : Int) * 7) * (1278862593610615212030729505756758885561584012059037 : Int) = (183835128762842990833106911655766049479149988468775 : Int) * 7 * 182694656230087887432961357965251269365940573151291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH4)) = N3.frac (183835128762842990833106911655766049479149988468775) (1278862593610615212030729505756758885561584012059037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1278862593610615212030729505756758885561584012059037 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1278862593610615212030729505756758885561584012059037 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (183835128762842990833106911655766049479149988468775 : Int) * 1278862593610615212030729505756758885561584012059037 = (183835128762842990833106911655766049479149988468775 : Int) * 1278862593610615212030729505756758885561584012059037 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH4)) = q11EdgeS005G020082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 3 2 q11EdgeS005G020082F00LogH4 q11EdgeS005G020082F00LogH3 q11EdgeS005G020082F00LogH4_exact hBridge32
theorem q11EdgeS005G020082F00LogH2_exact : hsum (q11EdgeS005G020082F00LogY ^ 2) 2 4 = q11EdgeS005G020082F00LogH2 := by
  have hBridge1 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge8 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F00LogH2 = N3.frac (5241703299206537086242579315196132096507713270140904700815021179320626067808) (26059163370928798935789172854469098418600413609762764049786847280865004244665) := by simp only [q11EdgeS005G020082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F00LogH3 = N3.frac (183835128762842990833106911655766049479149988468775) (1278862593610615212030729505756758885561584012059037) := by simp only [q11EdgeS005G020082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1278862593610615212030729505756758885561584012059037 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5211832674185759787157834570893819683720082721952552809957369456173000848933 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32497189434683052713001 : Int) * (183835128762842990833106911655766049479149988468775 : Int) * (5211832674185759787157834570893819683720082721952552809957369456173000848933 : Int) = (5974125004155459816948948860462482557526109637670378171530344629525043775 : Int) * 4075365641488647038624809 * 1278862593610615212030729505756758885561584012059037 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH3) = N3.frac (5974125004155459816948948860462482557526109637670378171530344629525043775) (5211832674185759787157834570893819683720082721952552809957369456173000848933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5211832674185759787157834570893819683720082721952552809957369456173000848933 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26059163370928798935789172854469098418600413609762764049786847280865004244665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5211832674185759787157834570893819683720082721952552809957369456173000848933 + (5974125004155459816948948860462482557526109637670378171530344629525043775 : Int) * 5) * (26059163370928798935789172854469098418600413609762764049786847280865004244665 : Int) = (5241703299206537086242579315196132096507713270140904700815021179320626067808 : Int) * 5 * 5211832674185759787157834570893819683720082721952552809957369456173000848933 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH3)) = N3.frac (5241703299206537086242579315196132096507713270140904700815021179320626067808) (26059163370928798935789172854469098418600413609762764049786847280865004244665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26059163370928798935789172854469098418600413609762764049786847280865004244665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26059163370928798935789172854469098418600413609762764049786847280865004244665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5241703299206537086242579315196132096507713270140904700815021179320626067808 : Int) * 26059163370928798935789172854469098418600413609762764049786847280865004244665 = (5241703299206537086242579315196132096507713270140904700815021179320626067808 : Int) * 26059163370928798935789172854469098418600413609762764049786847280865004244665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH3)) = q11EdgeS005G020082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 2 3 q11EdgeS005G020082F00LogH3 q11EdgeS005G020082F00LogH2 q11EdgeS005G020082F00LogH3_exact hBridge32
theorem q11EdgeS005G020082F00LogH1_exact : hsum (q11EdgeS005G020082F00LogY ^ 2) 1 5 = q11EdgeS005G020082F00LogH1 := by
  have hBridge1 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge8 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F00LogH1 = N3.frac (106711640923046852382283135425081113478245630352574107189827756720930627645907477219870940280342409409) (318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955) := by simp only [q11EdgeS005G020082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F00LogH2 = N3.frac (5241703299206537086242579315196132096507713270140904700815021179320626067808) (26059163370928798935789172854469098418600413609762764049786847280865004244665) := by simp only [q11EdgeS005G020082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26059163370928798935789172854469098418600413609762764049786847280865004244665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (106200619047822698450557012986410840433489388240423509899504099144875005356363207219987961989374893985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32497189434683052713001 : Int) * (5241703299206537086242579315196132096507713270140904700815021179320626067808 : Int) * (106200619047822698450557012986410840433489388240423509899504099144875005356363207219987961989374893985 : Int) = (170340625074717977242040812890091014918747370716865763441219192018540763181423333294326096989171808 : Int) * 4075365641488647038624809 * 26059163370928798935789172854469098418600413609762764049786847280865004244665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH2) = N3.frac (170340625074717977242040812890091014918747370716865763441219192018540763181423333294326096989171808) (106200619047822698450557012986410840433489388240423509899504099144875005356363207219987961989374893985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (106200619047822698450557012986410840433489388240423509899504099144875005356363207219987961989374893985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 106200619047822698450557012986410840433489388240423509899504099144875005356363207219987961989374893985 + (170340625074717977242040812890091014918747370716865763441219192018540763181423333294326096989171808 : Int) * 3) * (318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955 : Int) = (106711640923046852382283135425081113478245630352574107189827756720930627645907477219870940280342409409 : Int) * 3 * 106200619047822698450557012986410840433489388240423509899504099144875005356363207219987961989374893985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH2)) = N3.frac (106711640923046852382283135425081113478245630352574107189827756720930627645907477219870940280342409409) (318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (106711640923046852382283135425081113478245630352574107189827756720930627645907477219870940280342409409 : Int) * 318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955 = (106711640923046852382283135425081113478245630352574107189827756720930627645907477219870940280342409409 : Int) * 318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH2)) = q11EdgeS005G020082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 1 4 q11EdgeS005G020082F00LogH2 q11EdgeS005G020082F00LogH1 q11EdgeS005G020082F00LogH2_exact hBridge32
theorem q11EdgeS005G020082F00LogH0_exact : hsum (q11EdgeS005G020082F00LogY ^ 2) 0 6 = q11EdgeS005G020082F00LogH0 := by
  have hBridge1 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge8 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082F00LogH0 = N3.frac (433962296775642089074532620878665494959759743140237063433677904130105295418054235764102037090914272108062599251207622738882668) (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865) := by simp only [q11EdgeS005G020082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082F00LogH1 = N3.frac (106711640923046852382283135425081113478245630352574107189827756720930627645907477219870940280342409409) (318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955) := by simp only [q11EdgeS005G020082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32497189434683052713001 : Int) * (106711640923046852382283135425081113478245630352574107189827756720930627645907477219870940280342409409 : Int) * (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 : Int) = (1155942803320709951388588308573029705052276411164047532092484381357088836239899412968745483870550931897941906254018173008803 : Int) * 4075365641488647038624809 * 318601857143468095351671038959232521300468164721270529698512297434625016069089621659963885968124681955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH1) = N3.frac (1155942803320709951388588308573029705052276411164047532092484381357088836239899412968745483870550931897941906254018173008803) (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 + (1155942803320709951388588308573029705052276411164047532092484381357088836239899412968745483870550931897941906254018173008803 : Int) * 1) * (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 : Int) = (433962296775642089074532620878665494959759743140237063433677904130105295418054235764102037090914272108062599251207622738882668 : Int) * 1 * 432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH1)) = N3.frac (433962296775642089074532620878665494959759743140237063433677904130105295418054235764102037090914272108062599251207622738882668) (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (433962296775642089074532620878665494959759743140237063433677904130105295418054235764102037090914272108062599251207622738882668 : Int) * 432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 = (433962296775642089074532620878665494959759743140237063433677904130105295418054235764102037090914272108062599251207622738882668 : Int) * 432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082F00LogY ^ 2) * q11EdgeS005G020082F00LogH1)) = q11EdgeS005G020082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 0 5 q11EdgeS005G020082F00LogH1 q11EdgeS005G020082F00LogH0 q11EdgeS005G020082F00LogH1_exact hBridge32
theorem q11EdgeS005G020082F00LogP0_exact : (q11EdgeS005G020082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082F00LogP0 := by
  have hBridge1 : q11EdgeS005G020082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082F00LogP1_exact : (q11EdgeS005G020082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082F00LogP1 := by
  have hBridge1 : q11EdgeS005G020082F00LogP1 = N3.frac (32497189434683052713001) (4075365641488647038624809) := by simp only [q11EdgeS005G020082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge10 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (32497189434683052713001 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 1 * 4075365641488647038624809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F00LogP0 * (q11EdgeS005G020082F00LogY ^ 2)) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32497189434683052713001 : Int) * 4075365641488647038624809 = (32497189434683052713001 : Int) * 4075365641488647038624809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F00LogP0 * (q11EdgeS005G020082F00LogY ^ 2)) = q11EdgeS005G020082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 0 q11EdgeS005G020082F00LogP0 q11EdgeS005G020082F00LogP1 q11EdgeS005G020082F00LogP0_exact hBridge19
theorem q11EdgeS005G020082F00LogP2_exact : (q11EdgeS005G020082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082F00LogP2 := by
  have hBridge1 : q11EdgeS005G020082F00LogP2 = N3.frac (1056067321153675827172068824271606026474426001) (16608605111826171584814668905931933578721870286481) := by simp only [q11EdgeS005G020082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F00LogP1 = N3.frac (32497189434683052713001) (4075365641488647038624809) := by simp only [q11EdgeS005G020082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge10 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge9.trans hBridge8
  have hInt11 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16608605111826171584814668905931933578721870286481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32497189434683052713001 : Int) * (32497189434683052713001 : Int) * (16608605111826171584814668905931933578721870286481 : Int) = (1056067321153675827172068824271606026474426001 : Int) * 4075365641488647038624809 * 4075365641488647038624809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F00LogP1 * (q11EdgeS005G020082F00LogY ^ 2)) = N3.frac (1056067321153675827172068824271606026474426001) (16608605111826171584814668905931933578721870286481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16608605111826171584814668905931933578721870286481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16608605111826171584814668905931933578721870286481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1056067321153675827172068824271606026474426001 : Int) * 16608605111826171584814668905931933578721870286481 = (1056067321153675827172068824271606026474426001 : Int) * 16608605111826171584814668905931933578721870286481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F00LogP1 * (q11EdgeS005G020082F00LogY ^ 2)) = q11EdgeS005G020082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 1 q11EdgeS005G020082F00LogP1 q11EdgeS005G020082F00LogP2 q11EdgeS005G020082F00LogP1_exact hBridge19
theorem q11EdgeS005G020082F00LogP3_exact : (q11EdgeS005G020082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082F00LogP3 := by
  have hBridge1 : q11EdgeS005G020082F00LogP3 = N3.frac (34319219791309268429863081727033592513824053724986851545127265139001) (67686138625789088144906942479140515372988087298085101428017785145103907129) := by simp only [q11EdgeS005G020082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F00LogP2 = N3.frac (1056067321153675827172068824271606026474426001) (16608605111826171584814668905931933578721870286481) := by simp only [q11EdgeS005G020082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge10 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge9.trans hBridge8
  have hInt11 : (16608605111826171584814668905931933578721870286481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (67686138625789088144906942479140515372988087298085101428017785145103907129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1056067321153675827172068824271606026474426001 : Int) * (32497189434683052713001 : Int) * (67686138625789088144906942479140515372988087298085101428017785145103907129 : Int) = (34319219791309268429863081727033592513824053724986851545127265139001 : Int) * 16608605111826171584814668905931933578721870286481 * 4075365641488647038624809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F00LogP2 * (q11EdgeS005G020082F00LogY ^ 2)) = N3.frac (34319219791309268429863081727033592513824053724986851545127265139001) (67686138625789088144906942479140515372988087298085101428017785145103907129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67686138625789088144906942479140515372988087298085101428017785145103907129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (67686138625789088144906942479140515372988087298085101428017785145103907129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34319219791309268429863081727033592513824053724986851545127265139001 : Int) * 67686138625789088144906942479140515372988087298085101428017785145103907129 = (34319219791309268429863081727033592513824053724986851545127265139001 : Int) * 67686138625789088144906942479140515372988087298085101428017785145103907129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F00LogP2 * (q11EdgeS005G020082F00LogY ^ 2)) = q11EdgeS005G020082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 2 q11EdgeS005G020082F00LogP2 q11EdgeS005G020082F00LogP3 q11EdgeS005G020082F00LogP2_exact hBridge19
theorem q11EdgeS005G020082F00LogP4_exact : (q11EdgeS005G020082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082F00LogP4 := by
  have hBridge1 : q11EdgeS005G020082F00LogP4 = N3.frac (1115278186808701079231747718409289072263925421537122097315260183751412245750444082424852001) (275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361) := by simp only [q11EdgeS005G020082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F00LogP3 = N3.frac (34319219791309268429863081727033592513824053724986851545127265139001) (67686138625789088144906942479140515372988087298085101428017785145103907129) := by simp only [q11EdgeS005G020082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge10 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge9.trans hBridge8
  have hInt11 : (67686138625789088144906942479140515372988087298085101428017785145103907129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34319219791309268429863081727033592513824053724986851545127265139001 : Int) * (32497189434683052713001 : Int) * (275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361 : Int) = (1115278186808701079231747718409289072263925421537122097315260183751412245750444082424852001 : Int) * 67686138625789088144906942479140515372988087298085101428017785145103907129 * 4075365641488647038624809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F00LogP3 * (q11EdgeS005G020082F00LogY ^ 2)) = N3.frac (1115278186808701079231747718409289072263925421537122097315260183751412245750444082424852001) (275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1115278186808701079231747718409289072263925421537122097315260183751412245750444082424852001 : Int) * 275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361 = (1115278186808701079231747718409289072263925421537122097315260183751412245750444082424852001 : Int) * 275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F00LogP3 * (q11EdgeS005G020082F00LogY ^ 2)) = q11EdgeS005G020082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 3 q11EdgeS005G020082F00LogP3 q11EdgeS005G020082F00LogP4 q11EdgeS005G020082F00LogP3_exact hBridge19
theorem q11EdgeS005G020082F00LogP5_exact : (q11EdgeS005G020082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082F00LogP5 := by
  have hBridge1 : q11EdgeS005G020082F00LogP5 = N3.frac (36243406509092192682524868154406038062497156361069696859924256814572268122089138748409740509611798655988953565001) (1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049) := by simp only [q11EdgeS005G020082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F00LogP4 = N3.frac (1115278186808701079231747718409289072263925421537122097315260183751412245750444082424852001) (275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361) := by simp only [q11EdgeS005G020082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge10 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge9.trans hBridge8
  have hInt11 : (275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1115278186808701079231747718409289072263925421537122097315260183751412245750444082424852001 : Int) * (32497189434683052713001 : Int) * (1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049 : Int) = (36243406509092192682524868154406038062497156361069696859924256814572268122089138748409740509611798655988953565001 : Int) * 275845763760578437533914319445222962164907501923177947790919738038636377548995343428540161011363361 * 4075365641488647038624809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F00LogP4 * (q11EdgeS005G020082F00LogY ^ 2)) = N3.frac (36243406509092192682524868154406038062497156361069696859924256814572268122089138748409740509611798655988953565001) (1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36243406509092192682524868154406038062497156361069696859924256814572268122089138748409740509611798655988953565001 : Int) * 1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049 = (36243406509092192682524868154406038062497156361069696859924256814572268122089138748409740509611798655988953565001 : Int) * 1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F00LogP4 * (q11EdgeS005G020082F00LogY ^ 2)) = q11EdgeS005G020082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 4 q11EdgeS005G020082F00LogP4 q11EdgeS005G020082F00LogP5 q11EdgeS005G020082F00LogP4_exact hBridge19
theorem q11EdgeS005G020082F00LogP6_exact : (q11EdgeS005G020082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082F00LogP6 := by
  have hBridge1 : q11EdgeS005G020082F00LogP6 = N3.frac (1177808847084193786118872786615033431745901293422324393979189897773440323135132431673151977309695105554604374002559749628694943851278001) (4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641) := by simp only [q11EdgeS005G020082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082F00LogP5 = N3.frac (36243406509092192682524868154406038062497156361069696859924256814572268122089138748409740509611798655988953565001) (1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049) := by simp only [q11EdgeS005G020082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge10 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge9.trans hBridge8
  have hInt11 : (1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36243406509092192682524868154406038062497156361069696859924256814572268122089138748409740509611798655988953565001 : Int) * (32497189434683052713001 : Int) * (4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641 : Int) = (1177808847084193786118872786615033431745901293422324393979189897773440323135132431673151977309695105554604374002559749628694943851278001 : Int) * 1124172347980055530189984500182058351310928485010579262082040051295449887225491782730216341836477197860167941155723648223049 * 4075365641488647038624809 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082F00LogP5 * (q11EdgeS005G020082F00LogY ^ 2)) = N3.frac (1177808847084193786118872786615033431745901293422324393979189897773440323135132431673151977309695105554604374002559749628694943851278001) (4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1177808847084193786118872786615033431745901293422324393979189897773440323135132431673151977309695105554604374002559749628694943851278001 : Int) * 4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641 = (1177808847084193786118872786615033431745901293422324393979189897773440323135132431673151977309695105554604374002559749628694943851278001 : Int) * 4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082F00LogP5 * (q11EdgeS005G020082F00LogY ^ 2)) = q11EdgeS005G020082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00LogY ^ 2) 5 q11EdgeS005G020082F00LogP5 q11EdgeS005G020082F00LogP6 q11EdgeS005G020082F00LogP5_exact hBridge19
def q11EdgeS005G020082F00LogPositive : QI := ⟨((565231505381 : Rat) / 1099511627776), ((565231505383 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082F00LogPositive_exact : logPos q11EdgeS005G020082F00LogArgument q11EdgeS005G020082F00LogK = q11EdgeS005G020082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082F00LogArgument q11EdgeS005G020082F00LogK q11EdgeS005G020082F00LogDown q11EdgeS005G020082F00LogUp q11EdgeS005G020082F00LogY q11EdgeS005G020082F00LogH0 q11EdgeS005G020082F00LogP6 q11EdgeS005G020082F00LogPositive
    q11EdgeS005G020082F00LogDown_exact q11EdgeS005G020082F00LogUp_exact q11EdgeS005G020082F00LogY_exact q11EdgeS005G020082F00LogH0_exact q11EdgeS005G020082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F00LogDown = N3.frac (919241859277) (1099511627776) := by simp only [q11EdgeS005G020082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082F00LogUp = N3.frac (459620929639) (549755813888) := by simp only [q11EdgeS005G020082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082F00LogY = N3.frac (-180269768499) (2018753487053) := by simp only [q11EdgeS005G020082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082F00LogH0 = N3.frac (433962296775642089074532620878665494959759743140237063433677904130105295418054235764102037090914272108062599251207622738882668) (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865) := by simp only [q11EdgeS005G020082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082F00LogP6 = N3.frac (1177808847084193786118872786615033431745901293422324393979189897773440323135132431673151977309695105554604374002559749628694943851278001) (4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641) := by simp only [q11EdgeS005G020082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (919241859277 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2018753487053 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-180269768499 : Int) * 1 < (0 : Int) * 2018753487053 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G020082F00LogY) = N3.frac (180269768499) (2018753487053) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-180269768499) (2018753487053))
  have hInt18 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-180269768499 : Int) * (433962296775642089074532620878665494959759743140237063433677904130105295418054235764102037090914272108062599251207622738882668 : Int) * (873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845 : Int) = (-78230282777039333539546732722420762744455140216550238717168693817665597581506642506221040600993427249175537478415408897322506886283475332 : Int) * 2018753487053 * 432806353972321379123144032570092465254707466729073015901585419748748206581814336351133291607043721176164657344953604565873865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogH0) = N3.frac (-78230282777039333539546732722420762744455140216550238717168693817665597581506642506221040600993427249175537478415408897322506886283475332) (873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-78230282777039333539546732722420762744455140216550238717168693817665597581506642506221040600993427249175537478415408897322506886283475332 : Int) * (873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845 : Int) = (-156460565554078667079093465444841525488910280433100477434337387635331195163013285012442081201986854498351074956830817794645013772566950664 : Int) * 1 * 873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogH0)) = N3.frac (-156460565554078667079093465444841525488910280433100477434337387635331195163013285012442081201986854498351074956830817794645013772566950664) (873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9248744200309087373230290635553053752234463843888857867524515203795958165177343572513810767734104170650429939323485705955795715625065170351457883124533921366973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (180269768499 : Int) * (1177808847084193786118872786615033431745901293422324393979189897773440323135132431673151977309695105554604374002559749628694943851278001 : Int) * (9248744200309087373230290635553053752234463843888857867524515203795958165177343572513810767734104170650429939323485705955795715625065170351457883124533921366973 : Int) = (212323328199941704985703516937923102573979143557347089941109032295177562602362077351426042183262837506601899504974260098980238735561688725561490499 : Int) * 2018753487053 * 4581413362069537549752653452836444868632012555305798563850757019106943612261201043346590198329022076452760955291164470605500927455722394101457022641 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) = N3.frac (212323328199941704985703516937923102573979143557347089941109032295177562602362077351426042183262837506601899504974260098980238735561688725561490499) (9248744200309087373230290635553053752234463843888857867524515203795958165177343572513810767734104170650429939323485705955795715625065170351457883124533921366973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2018753487053 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-180269768499 : Int) * (-180269768499 : Int) * (4075365641488647038624809 : Int) = (32497189434683052713001 : Int) * 2018753487053 * 2018753487053 := by decide +kernel
  have hBridge37 : (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) = N3.frac (32497189434683052713001) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G020082F00LogY ^ 2) = (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogY) := pow_two q11EdgeS005G020082F00LogY
  have hBridge39 : (q11EdgeS005G020082F00LogY ^ 2) = N3.frac (32497189434683052713001) (4075365641488647038624809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4075365641488647038624809 - (32497189434683052713001 : Int) * 1) * (4075365641488647038624809 : Int) = (4042868452053963985911808 : Int) * 1 * 4075365641488647038624809 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2)) = N3.frac (4042868452053963985911808) (4075365641488647038624809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9248744200309087373230290635553053752234463843888857867524515203795958165177343572513810767734104170650429939323485705955795715625065170351457883124533921366973 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4075365641488647038624809 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (9174994206136642290949529121221870944864314854755709733661518852461007001544146229509075059656675374419371902021714852712607243323179853245316144411518882021376 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4042868452053963985911808 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (212323328199941704985703516937923102573979143557347089941109032295177562602362077351426042183262837506601899504974260098980238735561688725561490499 : Int) * 4075365641488647038624809 * (9174994206136642290949529121221870944864314854755709733661518852461007001544146229509075059656675374419371902021714852712607243323179853245316144411518882021376 : Int) = (212323328199941704985703516937923102573979143557347089941109032295177562602362077351426042183262837506601899504974260098980238735561688725561490499 : Int) * 9248744200309087373230290635553053752234463843888857867524515203795958165177343572513810767734104170650429939323485705955795715625065170351457883124533921366973 * (4042868452053963985911808 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) / ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2))) = N3.frac (212323328199941704985703516937923102573979143557347089941109032295177562602362077351426042183262837506601899504974260098980238735561688725561490499) (9174994206136642290949529121221870944864314854755709733661518852461007001544146229509075059656675374419371902021714852712607243323179853245316144411518882021376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (9174994206136642290949529121221870944864314854755709733661518852461007001544146229509075059656675374419371902021714852712607243323179853245316144411518882021376 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4587497103068321145474764560610935472432157427377854866830759426230503500772073114754537529828337687209685951010857426356303621661589926622658072205759441010688 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (212323328199941704985703516937923102573979143557347089941109032295177562602362077351426042183262837506601899504974260098980238735561688725561490499 : Int) * (4587497103068321145474764560610935472432157427377854866830759426230503500772073114754537529828337687209685951010857426356303621661589926622658072205759441010688 : Int) = (212323328199941704985703516937923102573979143557347089941109032295177562602362077351426042183262837506601899504974260098980238735561688725561490499 : Int) * 1 * 9174994206136642290949529121221870944864314854755709733661518852461007001544146229509075059656675374419371902021714852712607243323179853245316144411518882021376 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) / ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2)))) = N3.frac (212323328199941704985703516937923102573979143557347089941109032295177562602362077351426042183262837506601899504974260098980238735561688725561490499) (4587497103068321145474764560610935472432157427377854866830759426230503500772073114754537529828337687209685951010857426356303621661589926622658072205759441010688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G020082F00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G020082F00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G020082F00LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G020082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((459620929639 : Int) * 1099511627776 - (919241859277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G020082F00LogUp - q11EdgeS005G020082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (919241859277 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (919241859277 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (919241859277 : Int) = (1 : Int) * 1099511627776 * (919241859277 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082F00LogUp - q11EdgeS005G020082F00LogDown) / q11EdgeS005G020082F00LogDown) = N3.frac (1) (919241859277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4587497103068321145474764560610935472432157427377854866830759426230503500772073114754537529828337687209685951010857426356303621661589926622658072205759441010688 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (36044620095536809000158864404800207283395522643683145382241681206096813220352003044499937734365510399504675329371022635656671313055349423463741995902395607941120 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-156460565554078667079093465444841525488910280433100477434337387635331195163013285012442081201986854498351074956830817794645013772566950664 : Int) * 4587497103068321145474764560610935472432157427377854866830759426230503500772073114754537529828337687209685951010857426356303621661589926622658072205759441010688 - (212323328199941704985703516937923102573979143557347089941109032295177562602362077351426042183262837506601899504974260098980238735561688725561490499 : Int) * 873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845) * (36044620095536809000158864404800207283395522643683145382241681206096813220352003044499937734365510399504675329371022635656671313055349423463741995902395607941120 : Int) = (-6454586576217033344676589066887249960220703575098239943046832815338101273985808130486686981986780188638332133786796820266185324017740750983670527381461678966579 : Int) * 873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845 * 4587497103068321145474764560610935472432157427377854866830759426230503500772073114754537529828337687209685951010857426356303621661589926622658072205759441010688 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) / ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2))))) = N3.frac (-6454586576217033344676589066887249960220703575098239943046832815338101273985808130486686981986780188638332133786796820266185324017740750983670527381461678966579) (36044620095536809000158864404800207283395522643683145382241681206096813220352003044499937734365510399504675329371022635656671313055349423463741995902395607941120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G020082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36044620095536809000158864404800207283395522643683145382241681206096813220352003044499937734365510399504675329371022635656671313055349423463741995902395607941120 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3437482842973404788986097755889912346210052742355646646713417168245011636767578415346139691769171752882449658333875907483737117105040495249151420202483712000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-6454586576217033344676589066887249960220703575098239943046832815338101273985808130486686981986780188638332133786796820266185324017740750983670527381461678966579 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 36044620095536809000158864404800207283395522643683145382241681206096813220352003044499937734365510399504675329371022635656671313055349423463741995902395607941120) * (3437482842973404788986097755889912346210052742355646646713417168245011636767578415346139691769171752882449658333875907483737117105040495249151420202483712000000000000000000000 : Int) = (1767124196754327044696399875985067168520122850166656496552810599584008840247159501332046309964418991922906555405242481632059812787051921956433617963248535508958624731229044029 : Int) * 36044620095536809000158864404800207283395522643683145382241681206096813220352003044499937734365510399504675329371022635656671313055349423463741995902395607941120 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) / ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2))))) + ((q11EdgeS005G020082F00LogK : Rat) * L2.lo)) = N3.frac (1767124196754327044696399875985067168520122850166656496552810599584008840247159501332046309964418991922906555405242481632059812787051921956433617963248535508958624731229044029) (3437482842973404788986097755889912346210052742355646646713417168245011636767578415346139691769171752882449658333875907483737117105040495249151420202483712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4587497103068321145474764560610935472432157427377854866830759426230503500772073114754537529828337687209685951010857426356303621661589926622658072205759441010688 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-156460565554078667079093465444841525488910280433100477434337387635331195163013285012442081201986854498351074956830817794645013772566950664 : Int) * 4587497103068321145474764560610935472432157427377854866830759426230503500772073114754537529828337687209685951010857426356303621661589926622658072205759441010688 + (212323328199941704985703516937923102573979143557347089941109032295177562602362077351426042183262837506601899504974260098980238735561688725561490499 : Int) * 873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845) * (252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840 : Int) = (-45182106033495877846634129880662322334681753484404541895536521527473186924348187381520549045398804455828166024381851532917750099513297430624781905910419988811163 : Int) * 873729336300318822350029051247642369871581942282752130865572884788928133168717697244277348660117410341011460523621977909859527212908569845 * 4587497103068321145474764560610935472432157427377854866830759426230503500772073114754537529828337687209685951010857426356303621661589926622658072205759441010688 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) / ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2))))) = N3.frac (-45182106033495877846634129880662322334681753484404541895536521527473186924348187381520549045398804455828166024381851532917750099513297430624781905910419988811163) (252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (919241859277 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-45182106033495877846634129880662322334681753484404541895536521527473186924348187381520549045398804455828166024381851532917750099513297430624781905910419988811163 : Int) * 919241859277 + (1 : Int) * 252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840) * (252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840 : Int) = (-45182106033221399113836641973819507531316558002753167803695528248428290177378746672411229704787469102363568542548902034000436166304452184063248514439066806521243 : Int) * 252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840 * 919241859277 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) / ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2))))) + ((q11EdgeS005G020082F00LogUp - q11EdgeS005G020082F00LogDown) / q11EdgeS005G020082F00LogDown)) = N3.frac (-45182106033221399113836641973819507531316558002753167803695528248428290177378746672411229704787469102363568542548902034000436166304452184063248514439066806521243) (252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G020082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (24062379900813833522902684291229386423470369196489526526993920177715081457373048907422977842384202270177147608337131352386159819735283466744059941417385984000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-45182106033221399113836641973819507531316558002753167803695528248428290177378746672411229704787469102363568542548902034000436166304452184063248514439066806521243 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840) * (24062379900813833522902684291229386423470369196489526526993920177715081457373048907422977842384202270177147608337131352386159819735283466744059941417385984000000000000000000000 : Int) = (12369869377308693005039391286880898022089044829875254957739950659399253512875365114045227267062187086165906186575103960995360026057723346661500501030229867753790103531212100437 : Int) * 252312340668757663001112050833601450983768658505782017675691768442677692542464021311499564140558572796532727305597158449596699191387445964246193971316769255587840 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) / ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2))))) + ((q11EdgeS005G020082F00LogUp - q11EdgeS005G020082F00LogDown) / q11EdgeS005G020082F00LogDown)) + ((q11EdgeS005G020082F00LogK : Rat) * L2.hi)) = N3.frac (12369869377308693005039391286880898022089044829875254957739950659399253512875365114045227267062187086165906186575103960995360026057723346661500501030229867753790103531212100437) (24062379900813833522902684291229386423470369196489526526993920177715081457373048907422977842384202270177147608337131352386159819735283466744059941417385984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3437482842973404788986097755889912346210052742355646646713417168245011636767578415346139691769171752882449658333875907483737117105040495249151420202483712000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (565231505381 : Int) * 3437482842973404788986097755889912346210052742355646646713417168245011636767578415346139691769171752882449658333875907483737117105040495249151420202483712000000000000000000000 ≤ (1767124196754327044696399875985067168520122850166656496552810599584008840247159501332046309964418991922906555405242481632059812787051921956433617963248535508958624731229044029 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1767124196754327044696399875985067168520122850166656496552810599584008840247159501332046309964418991922906555405242481632059812787051921956433617963248535508958624731229044029 : Int) * 1099511627776 < ((565231505381 : Int)+1) * 3437482842973404788986097755889912346210052742355646646713417168245011636767578415346139691769171752882449658333875907483737117105040495249151420202483712000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) / ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2))))) + ((q11EdgeS005G020082F00LogK : Rat) * L2.lo))) = N3.frac (565231505381) 1099511627776 := root129_rdn_cert (565231505381 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24062379900813833522902684291229386423470369196489526526993920177715081457373048907422977842384202270177147608337131352386159819735283466744059941417385984000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((565231505383 : Int)-1) * 24062379900813833522902684291229386423470369196489526526993920177715081457373048907422977842384202270177147608337131352386159819735283466744059941417385984000000000000000000000 < (12369869377308693005039391286880898022089044829875254957739950659399253512875365114045227267062187086165906186575103960995360026057723346661500501030229867753790103531212100437 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (12369869377308693005039391286880898022089044829875254957739950659399253512875365114045227267062187086165906186575103960995360026057723346661500501030229867753790103531212100437 : Int) * 1099511627776 ≤ (565231505383 : Int) * 24062379900813833522902684291229386423470369196489526526993920177715081457373048907422977842384202270177147608337131352386159819735283466744059941417385984000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) / ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2))))) + ((q11EdgeS005G020082F00LogUp - q11EdgeS005G020082F00LogDown) / q11EdgeS005G020082F00LogDown)) + ((q11EdgeS005G020082F00LogK : Rat) * L2.hi))) = N3.frac (565231505383) 1099511627776 := root129_rup_cert (565231505383 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G020082F00LogPositive.lo = N3.frac (565231505381) (1099511627776) := by simp only [q11EdgeS005G020082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G020082F00LogPositive.hi = N3.frac (565231505383) (1099511627776) := by simp only [q11EdgeS005G020082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (565231505381 : Int) * 1099511627776 = (565231505381 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) / ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2))))) + ((q11EdgeS005G020082F00LogK : Rat) * L2.lo))) = q11EdgeS005G020082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (565231505383 : Int) * 1099511627776 = (565231505383 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G020082F00LogY * q11EdgeS005G020082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082F00LogY) * q11EdgeS005G020082F00LogP6) / ((1 : Rat) - (q11EdgeS005G020082F00LogY ^ 2))))) + ((q11EdgeS005G020082F00LogUp - q11EdgeS005G020082F00LogDown) / q11EdgeS005G020082F00LogDown)) + ((q11EdgeS005G020082F00LogK : Rat) * L2.hi))) = q11EdgeS005G020082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G020082F00LogValue : QI := ⟨((565231505381 : Rat) / 1099511627776), ((565231505383 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G020082F00LogValue_exact : logI q11EdgeS005G020082F00LogArgument = q11EdgeS005G020082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082F00LogArgument q11EdgeS005G020082F00LogK q11EdgeS005G020082F00LogPositive q11EdgeS005G020082F00LogValue q11EdgeS005G020082F00LogK_exact q11EdgeS005G020082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F00LogArgument = N3.frac (929256069377288738069734893854291456920800201) (555744847316001828742947680094673530025000000) := by simp only [q11EdgeS005G020082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (555744847316001828742947680094673530025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 555744847316001828742947680094673530025000000 < (929256069377288738069734893854291456920800201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082F00LogPositive.lo = N3.frac (565231505381) (1099511627776) := by simp only [q11EdgeS005G020082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082F00LogPositive.hi = N3.frac (565231505383) (1099511627776) := by simp only [q11EdgeS005G020082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082F00LogValue.lo = N3.frac (565231505381) (1099511627776) := by simp only [q11EdgeS005G020082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082F00LogValue.hi = N3.frac (565231505383) (1099511627776) := by simp only [q11EdgeS005G020082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (565231505381 : Int) * 1099511627776 = (565231505381 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082F00LogPositive.lo = q11EdgeS005G020082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (565231505383 : Int) * 1099511627776 = (565231505383 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082F00LogPositive.hi = q11EdgeS005G020082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082F00AtanMagnitude : Rat := ((7009756521843202798367 : Rat) / 7356221032550000000000)
def q11EdgeS005G020082F00AtanReduced : Rat := ((7009756521843202798367 : Rat) / 7356221032550000000000)
def q11EdgeS005G020082F00AtanRatio : Rat := ((5970362989722811193468 : Rat) / 50454153695729608395101)
def q11EdgeS005G020082F00AtanDown : Rat := ((65053945497 : Rat) / 549755813888)
def q11EdgeS005G020082F00AtanUp : Rat := ((130107890995 : Rat) / 1099511627776)
def q11EdgeS005G020082F00AtanIndex : Nat := 3
theorem q11EdgeS005G020082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082F00AtanArgument = q11EdgeS005G020082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082F00AtanArgument = N3.frac (7009756521843202798367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 7356221032550000000000 ≤ (7009756521843202798367 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G020082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082F00AtanMagnitude = N3.frac (7009756521843202798367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7009756521843202798367 : Int) * 7356221032550000000000 = (7009756521843202798367 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082F00AtanArgument = q11EdgeS005G020082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082F00AtanMagnitude = q11EdgeS005G020082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G020082F00AtanMagnitude = N3.frac (7009756521843202798367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7009756521843202798367 : Int) * 1 ≤ (1 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082F00AtanReduced = N3.frac (7009756521843202798367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7009756521843202798367 : Int) * 7356221032550000000000 = (7009756521843202798367 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082F00AtanMagnitude = q11EdgeS005G020082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082F00AtanIndex_exact : atIdx q11EdgeS005G020082F00AtanReduced = q11EdgeS005G020082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G020082F00AtanReduced = N3.frac (7009756521843202798367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 7356221032550000000000 ≤ (7009756521843202798367 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 7356221032550000000000 ≤ (7009756521843202798367 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 7356221032550000000000 ≤ (7009756521843202798367 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G020082F00AtanIndex]
theorem q11EdgeS005G020082F00AtanRatio_exact : (q11EdgeS005G020082F00AtanReduced - (q11EdgeS005G020082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082F00AtanReduced * ((q11EdgeS005G020082F00AtanIndex : Rat) / 4)) = q11EdgeS005G020082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G020082F00AtanReduced = N3.frac (7009756521843202798367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G020082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G020082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G020082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7009756521843202798367 : Int) * 4 - (3 : Int) * 7356221032550000000000) * (7356221032550000000000 : Int) = (1492590747430702798367 : Int) * 7356221032550000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082F00AtanReduced - ((q11EdgeS005G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1492590747430702798367) (7356221032550000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7009756521843202798367 : Int) * (3 : Int) * (29424884130200000000000 : Int) = (21029269565529608395101 : Int) * 7356221032550000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082F00AtanReduced * ((q11EdgeS005G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21029269565529608395101) (29424884130200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 29424884130200000000000 + (21029269565529608395101 : Int) * 1) * (29424884130200000000000 : Int) = (50454153695729608395101 : Int) * 1 * 29424884130200000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082F00AtanReduced * ((q11EdgeS005G020082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (50454153695729608395101) (29424884130200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (29424884130200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50454153695729608395101 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50454153695729608395101 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1492590747430702798367 : Int) * 29424884130200000000000 * (50454153695729608395101 : Int) = (5970362989722811193468 : Int) * 7356221032550000000000 * (50454153695729608395101 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082F00AtanReduced - ((q11EdgeS005G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082F00AtanReduced * ((q11EdgeS005G020082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5970362989722811193468) (50454153695729608395101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082F00AtanRatio = N3.frac (5970362989722811193468) (50454153695729608395101) := by simp only [q11EdgeS005G020082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (50454153695729608395101 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (50454153695729608395101 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5970362989722811193468 : Int) * 50454153695729608395101 = (5970362989722811193468 : Int) * 50454153695729608395101 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082F00AtanReduced - ((q11EdgeS005G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082F00AtanReduced * ((q11EdgeS005G020082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082F00AtanDown_exact : rdn q11EdgeS005G020082F00AtanRatio = q11EdgeS005G020082F00AtanDown := by
  have hBridge1 : q11EdgeS005G020082F00AtanRatio = N3.frac (5970362989722811193468) (50454153695729608395101) := by simp only [q11EdgeS005G020082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (50454153695729608395101 : Nat) := by decide +kernel
  have hInt3 : (130107890994 : Int) * 50454153695729608395101 ≤ (5970362989722811193468 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5970362989722811193468 : Int) * 1099511627776 < ((130107890994 : Int)+1) * 50454153695729608395101 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082F00AtanRatio) = N3.frac (130107890994) 1099511627776 := root129_rdn_cert (130107890994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (130107890994 : Int) * 549755813888 = (65053945497 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082F00AtanRatio) = q11EdgeS005G020082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082F00AtanUp_exact : rup q11EdgeS005G020082F00AtanRatio = q11EdgeS005G020082F00AtanUp := by
  have hBridge1 : q11EdgeS005G020082F00AtanRatio = N3.frac (5970362989722811193468) (50454153695729608395101) := by simp only [q11EdgeS005G020082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (50454153695729608395101 : Nat) := by decide +kernel
  have hInt3 : ((130107890995 : Int)-1) * 50454153695729608395101 < (5970362989722811193468 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5970362989722811193468 : Int) * 1099511627776 ≤ (130107890995 : Int) * 50454153695729608395101 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082F00AtanRatio) = N3.frac (130107890995) 1099511627776 := root129_rup_cert (130107890995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082F00AtanUp = N3.frac (130107890995) (1099511627776) := by simp only [q11EdgeS005G020082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (130107890995 : Int) * 1099511627776 = (130107890995 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082F00AtanRatio) = q11EdgeS005G020082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082F00AtanH0 : Rat := ((966371592174880438735571859612988472927919037643564933241841390101857859524968212031767337397662507716670456709459926093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G020082F00AtanH1 : Rat := ((3185602812274309630677244428982619759918123241217140670568493234703732113240068856632267489643049 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G020082F00AtanH2 : Rat := ((2104705501492899331199681394545702694671390990937332724848756631628749293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G020082F00AtanH3 : Rat := ((993964776582697854173559765728919989111720967975 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G020082F00AtanH4 : Rat := ((3286457861517690411248903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G020082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082F00AtanP1 : Rat := ((4232015824726646577009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G020082F00AtanP2 : Rat := ((17909957940736758601243060428710896567386081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G020082F00AtanP3 : Rat := ((75795225425386626250940261921627946827343290166496287665201211729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G020082F00AtanP4 : Rat := ((320766593438959674720935701226686682807040252051757547361235919307726648804116912538561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G020082F00AtanP5 : Rat := ((1357489299477335868658150277095826247335418085712247138244070065599909584386172352488176400032454783368544049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G020082F00AtanP6 : Rat := ((5744916197285175278315629020974583947899234170496917558720335844538044942052081104115372270167749122008329984051352531729887169441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G020082F00AtanH6_exact : hsum (-q11EdgeS005G020082F00AtanDown ^ 2) 6 0 = q11EdgeS005G020082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge8 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (-4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082F00AtanH5_exact : hsum (-q11EdgeS005G020082F00AtanDown ^ 2) 5 1 = q11EdgeS005G020082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge8 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (-4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4232015824726646577009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH6)) = q11EdgeS005G020082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F00AtanDown ^ 2) 5 0 q11EdgeS005G020082F00AtanH6 q11EdgeS005G020082F00AtanH5 q11EdgeS005G020082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0507bf2d52efc473 : q11EdgeS005G020082F00AtanH4 = N3.frac (3286457861517690411248903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanH4_exact : hsum (-q11EdgeS005G020082F00AtanDown ^ 2) 4 2 = q11EdgeS005G020082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge8 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (-4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F00AtanH4 = N3.frac (3286457861517690411248903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0507bf2d52efc473
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4232015824726646577009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4232015824726646577009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH5) = N3.frac (-4232015824726646577009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4232015824726646577009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3286457861517690411248903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH5)) = N3.frac (3286457861517690411248903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3286457861517690411248903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3286457861517690411248903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH5)) = q11EdgeS005G020082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F00AtanDown ^ 2) 4 1 q11EdgeS005G020082F00AtanH5 q11EdgeS005G020082F00AtanH4 q11EdgeS005G020082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_765b0a3ce0e2c77f : q11EdgeS005G020082F00AtanH3 = N3.frac (993964776582697854173559765728919989111720967975) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanH3_exact : hsum (-q11EdgeS005G020082F00AtanDown ^ 2) 3 3 = q11EdgeS005G020082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge8 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (-4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F00AtanH3 = N3.frac (993964776582697854173559765728919989111720967975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_765b0a3ce0e2c77f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F00AtanH4 = N3.frac (3286457861517690411248903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0507bf2d52efc473
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4232015824726646577009 : Int) * (3286457861517690411248903 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1545371297471128870210508109074940985961807903 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH4) = N3.frac (-1545371297471128870210508109074940985961807903) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1545371297471128870210508109074940985961807903 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (993964776582697854173559765728919989111720967975 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH4)) = N3.frac (993964776582697854173559765728919989111720967975) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (993964776582697854173559765728919989111720967975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (993964776582697854173559765728919989111720967975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH4)) = q11EdgeS005G020082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F00AtanDown ^ 2) 3 2 q11EdgeS005G020082F00AtanH4 q11EdgeS005G020082F00AtanH3 q11EdgeS005G020082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_122f363fa04b8681 : q11EdgeS005G020082F00AtanH2 = N3.frac (2104705501492899331199681394545702694671390990937332724848756631628749293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanH2_exact : hsum (-q11EdgeS005G020082F00AtanDown ^ 2) 2 4 = q11EdgeS005G020082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge8 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (-4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F00AtanH2 = N3.frac (2104705501492899331199681394545702694671390990937332724848756631628749293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_122f363fa04b8681
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F00AtanH3 = N3.frac (993964776582697854173559765728919989111720967975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_765b0a3ce0e2c77f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4232015824726646577009 : Int) * (993964776582697854173559765728919989111720967975 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4206474663718863066044682207124228936710114498229266828260165860286775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH3) = N3.frac (-4206474663718863066044682207124228936710114498229266828260165860286775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4206474663718863066044682207124228936710114498229266828260165860286775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2104705501492899331199681394545702694671390990937332724848756631628749293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH3)) = N3.frac (2104705501492899331199681394545702694671390990937332724848756631628749293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2104705501492899331199681394545702694671390990937332724848756631628749293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2104705501492899331199681394545702694671390990937332724848756631628749293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH3)) = q11EdgeS005G020082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F00AtanDown ^ 2) 2 3 q11EdgeS005G020082F00AtanH3 q11EdgeS005G020082F00AtanH2 q11EdgeS005G020082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dcf6d7f454f74fa0 : q11EdgeS005G020082F00AtanH1 = N3.frac (3185602812274309630677244428982619759918123241217140670568493234703732113240068856632267489643049) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanH1_exact : hsum (-q11EdgeS005G020082F00AtanDown ^ 2) 1 5 = q11EdgeS005G020082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge8 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (-4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F00AtanH1 = N3.frac (3185602812274309630677244428982619759918123241217140670568493234703732113240068856632267489643049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dcf6d7f454f74fa0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F00AtanH2 = N3.frac (2104705501492899331199681394545702694671390990937332724848756631628749293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_122f363fa04b8681
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4232015824726646577009 : Int) * (2104705501492899331199681394545702694671390990937332724848756631628749293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-8907146988707182641547894603811074977866785619431386411558269436717673744907531850234278804637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH2) = N3.frac (-8907146988707182641547894603811074977866785619431386411558269436717673744907531850234278804637) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-8907146988707182641547894603811074977866785619431386411558269436717673744907531850234278804637 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3185602812274309630677244428982619759918123241217140670568493234703732113240068856632267489643049 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH2)) = N3.frac (3185602812274309630677244428982619759918123241217140670568493234703732113240068856632267489643049) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3185602812274309630677244428982619759918123241217140670568493234703732113240068856632267489643049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3185602812274309630677244428982619759918123241217140670568493234703732113240068856632267489643049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH2)) = q11EdgeS005G020082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F00AtanDown ^ 2) 1 4 q11EdgeS005G020082F00AtanH2 q11EdgeS005G020082F00AtanH1 q11EdgeS005G020082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_599ce004a4bc3a76 : q11EdgeS005G020082F00AtanH0 = N3.frac (966371592174880438735571859612988472927919037643564933241841390101857859524968212031767337397662507716670456709459926093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanH0_exact : hsum (-q11EdgeS005G020082F00AtanDown ^ 2) 0 6 = q11EdgeS005G020082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge8 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (-4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082F00AtanH0 = N3.frac (966371592174880438735571859612988472927919037643564933241841390101857859524968212031767337397662507716670456709459926093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_599ce004a4bc3a76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082F00AtanH1 = N3.frac (3185602812274309630677244428982619759918123241217140670568493234703732113240068856632267489643049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dcf6d7f454f74fa0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4232015824726646577009 : Int) * (3185602812274309630677244428982619759918123241217140670568493234703732113240068856632267489643049 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4493840504279529054983688454550171229245737980703672656404559378756724924723057433480183122701813672804856971700020147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH1) = N3.frac (-4493840504279529054983688454550171229245737980703672656404559378756724924723057433480183122701813672804856971700020147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4493840504279529054983688454550171229245737980703672656404559378756724924723057433480183122701813672804856971700020147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966371592174880438735571859612988472927919037643564933241841390101857859524968212031767337397662507716670456709459926093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH1)) = N3.frac (966371592174880438735571859612988472927919037643564933241841390101857859524968212031767337397662507716670456709459926093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966371592174880438735571859612988472927919037643564933241841390101857859524968212031767337397662507716670456709459926093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966371592174880438735571859612988472927919037643564933241841390101857859524968212031767337397662507716670456709459926093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082F00AtanDown ^ 2)) * q11EdgeS005G020082F00AtanH1)) = q11EdgeS005G020082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082F00AtanDown ^ 2) 0 5 q11EdgeS005G020082F00AtanH1 q11EdgeS005G020082F00AtanH0 q11EdgeS005G020082F00AtanH1_exact hBridge33
theorem q11EdgeS005G020082F00AtanP0_exact : (q11EdgeS005G020082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G020082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_63dc335d51c294d8 : q11EdgeS005G020082F00AtanP1 = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanP1_exact : (q11EdgeS005G020082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G020082F00AtanP1 = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63dc335d51c294d8
  have hBridge2 : q11EdgeS005G020082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge10 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4232015824726646577009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F00AtanP0 * (q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4232015824726646577009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4232015824726646577009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F00AtanP0 * (q11EdgeS005G020082F00AtanDown ^ 2)) = q11EdgeS005G020082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00AtanDown ^ 2) 0 q11EdgeS005G020082F00AtanP0 q11EdgeS005G020082F00AtanP1 q11EdgeS005G020082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5e54ec9f6aa9a965 : q11EdgeS005G020082F00AtanP2 = N3.frac (17909957940736758601243060428710896567386081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanP2_exact : (q11EdgeS005G020082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G020082F00AtanP2 = N3.frac (17909957940736758601243060428710896567386081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e54ec9f6aa9a965
  have hBridge2 : q11EdgeS005G020082F00AtanP1 = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63dc335d51c294d8
  have hBridge3 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge10 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4232015824726646577009 : Int) * (4232015824726646577009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (17909957940736758601243060428710896567386081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F00AtanP1 * (q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (17909957940736758601243060428710896567386081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17909957940736758601243060428710896567386081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (17909957940736758601243060428710896567386081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F00AtanP1 * (q11EdgeS005G020082F00AtanDown ^ 2)) = q11EdgeS005G020082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00AtanDown ^ 2) 1 q11EdgeS005G020082F00AtanP1 q11EdgeS005G020082F00AtanP2 q11EdgeS005G020082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6ce181a82514f41 : q11EdgeS005G020082F00AtanP3 = N3.frac (75795225425386626250940261921627946827343290166496287665201211729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanP3_exact : (q11EdgeS005G020082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G020082F00AtanP3 = N3.frac (75795225425386626250940261921627946827343290166496287665201211729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e6ce181a82514f41
  have hBridge2 : q11EdgeS005G020082F00AtanP2 = N3.frac (17909957940736758601243060428710896567386081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e54ec9f6aa9a965
  have hBridge3 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge10 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17909957940736758601243060428710896567386081 : Int) * (4232015824726646577009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (75795225425386626250940261921627946827343290166496287665201211729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F00AtanP2 * (q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (75795225425386626250940261921627946827343290166496287665201211729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75795225425386626250940261921627946827343290166496287665201211729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (75795225425386626250940261921627946827343290166496287665201211729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F00AtanP2 * (q11EdgeS005G020082F00AtanDown ^ 2)) = q11EdgeS005G020082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00AtanDown ^ 2) 2 q11EdgeS005G020082F00AtanP2 q11EdgeS005G020082F00AtanP3 q11EdgeS005G020082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3d6fc3348bcd309e : q11EdgeS005G020082F00AtanP4 = N3.frac (320766593438959674720935701226686682807040252051757547361235919307726648804116912538561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanP4_exact : (q11EdgeS005G020082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G020082F00AtanP4 = N3.frac (320766593438959674720935701226686682807040252051757547361235919307726648804116912538561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3d6fc3348bcd309e
  have hBridge2 : q11EdgeS005G020082F00AtanP3 = N3.frac (75795225425386626250940261921627946827343290166496287665201211729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e6ce181a82514f41
  have hBridge3 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge10 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75795225425386626250940261921627946827343290166496287665201211729 : Int) * (4232015824726646577009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (320766593438959674720935701226686682807040252051757547361235919307726648804116912538561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F00AtanP3 * (q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (320766593438959674720935701226686682807040252051757547361235919307726648804116912538561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320766593438959674720935701226686682807040252051757547361235919307726648804116912538561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (320766593438959674720935701226686682807040252051757547361235919307726648804116912538561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F00AtanP3 * (q11EdgeS005G020082F00AtanDown ^ 2)) = q11EdgeS005G020082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00AtanDown ^ 2) 3 q11EdgeS005G020082F00AtanP3 q11EdgeS005G020082F00AtanP4 q11EdgeS005G020082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0c3426a8595c7720 : q11EdgeS005G020082F00AtanP5 = N3.frac (1357489299477335868658150277095826247335418085712247138244070065599909584386172352488176400032454783368544049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanP5_exact : (q11EdgeS005G020082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G020082F00AtanP5 = N3.frac (1357489299477335868658150277095826247335418085712247138244070065599909584386172352488176400032454783368544049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0c3426a8595c7720
  have hBridge2 : q11EdgeS005G020082F00AtanP4 = N3.frac (320766593438959674720935701226686682807040252051757547361235919307726648804116912538561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3d6fc3348bcd309e
  have hBridge3 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge10 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320766593438959674720935701226686682807040252051757547361235919307726648804116912538561 : Int) * (4232015824726646577009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1357489299477335868658150277095826247335418085712247138244070065599909584386172352488176400032454783368544049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F00AtanP4 * (q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (1357489299477335868658150277095826247335418085712247138244070065599909584386172352488176400032454783368544049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1357489299477335868658150277095826247335418085712247138244070065599909584386172352488176400032454783368544049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1357489299477335868658150277095826247335418085712247138244070065599909584386172352488176400032454783368544049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F00AtanP4 * (q11EdgeS005G020082F00AtanDown ^ 2)) = q11EdgeS005G020082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00AtanDown ^ 2) 4 q11EdgeS005G020082F00AtanP4 q11EdgeS005G020082F00AtanP5 q11EdgeS005G020082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_32fac07652dbc915 : q11EdgeS005G020082F00AtanP6 = N3.frac (5744916197285175278315629020974583947899234170496917558720335844538044942052081104115372270167749122008329984051352531729887169441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanP6_exact : (q11EdgeS005G020082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G020082F00AtanP6 = N3.frac (5744916197285175278315629020974583947899234170496917558720335844538044942052081104115372270167749122008329984051352531729887169441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_32fac07652dbc915
  have hBridge2 : q11EdgeS005G020082F00AtanP5 = N3.frac (1357489299477335868658150277095826247335418085712247138244070065599909584386172352488176400032454783368544049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0c3426a8595c7720
  have hBridge3 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65053945497 : Int) * (65053945497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4232015824726646577009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082F00AtanDown ^ 2) = (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanDown) := pow_two q11EdgeS005G020082F00AtanDown
  have hBridge10 : (q11EdgeS005G020082F00AtanDown ^ 2) = N3.frac (4232015824726646577009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1357489299477335868658150277095826247335418085712247138244070065599909584386172352488176400032454783368544049 : Int) * (4232015824726646577009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5744916197285175278315629020974583947899234170496917558720335844538044942052081104115372270167749122008329984051352531729887169441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082F00AtanP5 * (q11EdgeS005G020082F00AtanDown ^ 2)) = N3.frac (5744916197285175278315629020974583947899234170496917558720335844538044942052081104115372270167749122008329984051352531729887169441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5744916197285175278315629020974583947899234170496917558720335844538044942052081104115372270167749122008329984051352531729887169441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5744916197285175278315629020974583947899234170496917558720335844538044942052081104115372270167749122008329984051352531729887169441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082F00AtanP5 * (q11EdgeS005G020082F00AtanDown ^ 2)) = q11EdgeS005G020082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082F00AtanDown ^ 2) 5 q11EdgeS005G020082F00AtanP5 q11EdgeS005G020082F00AtanP6 q11EdgeS005G020082F00AtanP5_exact hBridge19
def q11EdgeS005G020082F00AtanSeries : QI := ⟨((247002193695833055564997189663502194998314881599571234713993266384861715041558881952111526174039500530718913406645314455896623958485512631063621922705213767 : Rat) / (5005 * 2 ^ 507)), ((247002193698028096722711010031170636307613951218269823990041160393671020188290724452017402319777394666718770447341553982351893924850262225249047143960704697 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G020082F00AtanShifted : QI := ⟨((152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103 : Rat) / (477313995361328125 * 2 ^ 507)), ((152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G020082F00AtanPositive : QI := ⟨((152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103 : Rat) / (477313995361328125 * 2 ^ 507)), ((152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G020082F00AtanValue : QI := ⟨((837042612783 : Rat) / 1099511627776), ((837042612785 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_daaf9f77bbe4836f : q11EdgeS005G020082F00AtanSeries.lo = N3.frac (247002193695833055564997189663502194998314881599571234713993266384861715041558881952111526174039500530718913406645314455896623958485512631063621922705213767) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf2ed6d12cf42e19 : q11EdgeS005G020082F00AtanSeries.hi = N3.frac (247002193698028096722711010031170636307613951218269823990041160393671020188290724452017402319777394666718770447341553982351893924850262225249047143960704697) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanSeries_exact : atser q11EdgeS005G020082F00AtanRatio = q11EdgeS005G020082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082F00AtanRatio q11EdgeS005G020082F00AtanDown q11EdgeS005G020082F00AtanUp q11EdgeS005G020082F00AtanH0 q11EdgeS005G020082F00AtanP6 q11EdgeS005G020082F00AtanSeries
    q11EdgeS005G020082F00AtanDown_exact q11EdgeS005G020082F00AtanUp_exact q11EdgeS005G020082F00AtanH0_exact q11EdgeS005G020082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F00AtanDown = N3.frac (65053945497) (549755813888) := by simp only [q11EdgeS005G020082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082F00AtanUp = N3.frac (130107890995) (1099511627776) := by simp only [q11EdgeS005G020082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082F00AtanH0 = N3.frac (966371592174880438735571859612988472927919037643564933241841390101857859524968212031767337397662507716670456709459926093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_599ce004a4bc3a76
  have hBridge7 : q11EdgeS005G020082F00AtanP6 = N3.frac (5744916197285175278315629020974583947899234170496917558720335844538044942052081104115372270167749122008329984051352531729887169441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_32fac07652dbc915
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (65053945497 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G020082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (65053945497 : Int) * (966371592174880438735571859612988472927919037643564933241841390101857859524968212031767337397662507716670456709459926093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (62866284887193783753995339350390287631142105084493164479895193311604976471978364376172131999652346592200621809087303996359670153221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanH0) = N3.frac (62866284887193783753995339350390287631142105084493164479895193311604976471978364376172131999652346592200621809087303996359670153221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65053945497 : Int) * (5744916197285175278315629020974583947899234170496917558720335844538044942052081104115372270167749122008329984051352531729887169441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (373729465183022291921636736293752053968887867375546480271495025096113440803192607482545010063357910430299501962467566848289043046774417957177 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanP6) = N3.frac (373729465183022291921636736293752053968887867375546480271495025096113440803192607482545010063357910430299501962467566848289043046774417957177) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (373729465183022291921636736293752053968887867375546480271495025096113440803192607482545010063357910430299501962467566848289043046774417957177 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (373729465183022291921636736293752053968887867375546480271495025096113440803192607482545010063357910430299501962467566848289043046774417957177 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanP6) / (13 : Rat)) = N3.frac (373729465183022291921636736293752053968887867375546480271495025096113440803192607482545010063357910430299501962467566848289043046774417957177) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((62866284887193783753995339350390287631142105084493164479895193311604976471978364376172131999652346592200621809087303996359670153221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (373729465183022291921636736293752053968887867375546480271495025096113440803192607482545010063357910430299501962467566848289043046774417957177 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (247002193695833055564997189663502194998314881599571234713993266384861715041558881952111526174039500530718913406645314455896623958485512631063621922705213767 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanH0) - ((q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanP6) / (13 : Rat))) = N3.frac (247002193695833055564997189663502194998314881599571234713993266384861715041558881952111526174039500530718913406645314455896623958485512631063621922705213767) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((62866284887193783753995339350390287631142105084493164479895193311604976471978364376172131999652346592200621809087303996359670153221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (373729465183022291921636736293752053968887867375546480271495025096113440803192607482545010063357910430299501962467566848289043046774417957177 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (247002193696120827253188116828281855285261070681127278371872437174670766210882889301529984481801060188467698997676645072407723984958695194209638224532240057 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanH0) + ((q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanP6) / (13 : Rat))) = N3.frac (247002193696120827253188116828281855285261070681127278371872437174670766210882889301529984481801060188467698997676645072407723984958695194209638224532240057) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((130107890995 : Int) * 549755813888 - (65053945497 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G020082F00AtanUp - q11EdgeS005G020082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((247002193696120827253188116828281855285261070681127278371872437174670766210882889301529984481801060188467698997676645072407723984958695194209638224532240057 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (247002193698028096722711010031170636307613951218269823990041160393671020188290724452017402319777394666718770447341553982351893924850262225249047143960704697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanH0) + ((q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G020082F00AtanUp - q11EdgeS005G020082F00AtanDown)) = N3.frac (247002193698028096722711010031170636307613951218269823990041160393671020188290724452017402319777394666718770447341553982351893924850262225249047143960704697) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G020082F00AtanSeries.lo = N3.frac (247002193695833055564997189663502194998314881599571234713993266384861715041558881952111526174039500530718913406645314455896623958485512631063621922705213767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_daaf9f77bbe4836f
  have hBridge52 : q11EdgeS005G020082F00AtanSeries.hi = N3.frac (247002193698028096722711010031170636307613951218269823990041160393671020188290724452017402319777394666718770447341553982351893924850262225249047143960704697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf2ed6d12cf42e19
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (247002193695833055564997189663502194998314881599571234713993266384861715041558881952111526174039500530718913406645314455896623958485512631063621922705213767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (247002193695833055564997189663502194998314881599571234713993266384861715041558881952111526174039500530718913406645314455896623958485512631063621922705213767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanH0) - ((q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanP6) / (13 : Rat))) = q11EdgeS005G020082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (247002193698028096722711010031170636307613951218269823990041160393671020188290724452017402319777394666718770447341553982351893924850262225249047143960704697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (247002193698028096722711010031170636307613951218269823990041160393671020188290724452017402319777394666718770447341553982351893924850262225249047143960704697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanH0) + ((q11EdgeS005G020082F00AtanDown * q11EdgeS005G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G020082F00AtanUp - q11EdgeS005G020082F00AtanDown)) = q11EdgeS005G020082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_700b015fecc82b4a : q11EdgeS005G020082F00AtanShifted.lo = N3.frac (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bcf171afb64f9b2 : q11EdgeS005G020082F00AtanShifted.hi = N3.frac (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanShifted_exact : atanS q11EdgeS005G020082F00AtanReduced = q11EdgeS005G020082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082F00AtanReduced q11EdgeS005G020082F00AtanRatio q11EdgeS005G020082F00AtanIndex q11EdgeS005G020082F00AtanSeries q11EdgeS005G020082F00AtanShifted
    q11EdgeS005G020082F00AtanIndex_exact q11EdgeS005G020082F00AtanRatio_exact q11EdgeS005G020082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082F00AtanSeries.lo = N3.frac (247002193695833055564997189663502194998314881599571234713993266384861715041558881952111526174039500530718913406645314455896623958485512631063621922705213767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_daaf9f77bbe4836f
  have hBridge9 : q11EdgeS005G020082F00AtanSeries.hi = N3.frac (247002193698028096722711010031170636307613951218269823990041160393671020188290724452017402319777394666718770447341553982351893924850262225249047143960704697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf2ed6d12cf42e19
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (247002193695833055564997189663502194998314881599571234713993266384861715041558881952111526174039500530718913406645314455896623958485512631063621922705213767 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G020082F00AtanSeries.lo) = N3.frac (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (247002193698028096722711010031170636307613951218269823990041160393671020188290724452017402319777394666718770447341553982351893924850262225249047143960704697 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G020082F00AtanSeries.hi) = N3.frac (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082F00AtanShifted.lo = N3.frac (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_700b015fecc82b4a
  have hBridge21 : q11EdgeS005G020082F00AtanShifted.hi = N3.frac (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bcf171afb64f9b2
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G020082F00AtanSeries.lo) = q11EdgeS005G020082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G020082F00AtanSeries.hi) = q11EdgeS005G020082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_701fe26aea224927 : q11EdgeS005G020082F00AtanPositive.lo = N3.frac (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_308e774db0d752ab : q11EdgeS005G020082F00AtanPositive.hi = N3.frac (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082F00AtanPositive_exact : atanP q11EdgeS005G020082F00AtanMagnitude = q11EdgeS005G020082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082F00AtanMagnitude q11EdgeS005G020082F00AtanReduced q11EdgeS005G020082F00AtanShifted q11EdgeS005G020082F00AtanPositive
    q11EdgeS005G020082F00AtanReduced_exact q11EdgeS005G020082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F00AtanMagnitude = N3.frac (7009756521843202798367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7009756521843202798367 : Int) * 1 ≤ (1 : Int) * 7356221032550000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082F00AtanShifted.lo = N3.frac (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_700b015fecc82b4a
  have hBridge10 : q11EdgeS005G020082F00AtanShifted.hi = N3.frac (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bcf171afb64f9b2
  have hBridge11 : q11EdgeS005G020082F00AtanPositive.lo = N3.frac (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_701fe26aea224927
  have hBridge12 : q11EdgeS005G020082F00AtanPositive.hi = N3.frac (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_308e774db0d752ab
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G020082F00AtanShifted.lo = q11EdgeS005G020082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G020082F00AtanShifted.hi = q11EdgeS005G020082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G020082F00AtanValue_exact : atanI q11EdgeS005G020082F00AtanArgument = q11EdgeS005G020082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082F00AtanArgument q11EdgeS005G020082F00AtanMagnitude q11EdgeS005G020082F00AtanPositive q11EdgeS005G020082F00AtanValue
    q11EdgeS005G020082F00AtanMagnitude_exact q11EdgeS005G020082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F00AtanArgument = N3.frac (7009756521843202798367) (7356221032550000000000) := by simp only [q11EdgeS005G020082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (7356221032550000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 7356221032550000000000 ≤ (7009756521843202798367 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G020082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082F00AtanPositive.lo = N3.frac (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_701fe26aea224927
  have hBridge10 : q11EdgeS005G020082F00AtanPositive.hi = N3.frac (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_308e774db0d752ab
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (837042612783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61935682948601331115156385445385076132097655288647443622376454103768947742347076324698676051745218342478522028043870432301128742643600059650669450114432196069056397180928 rfl
  have hInt13 : (152250844960334737747237034453988943746084860194965047588867530007197332615954523072638584162625578644962067527572156017009687716929722253282993547099221406851780950270103 : Int) * 1099511627776 < ((837042612783 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138056016178842395196074259484084330079380536123041268186264577357670867333402388362688614134914331297904630487317923456872850371274324650211504385149567803930943602819071 rfl
  have hBridge14 : (rdn q11EdgeS005G020082F00AtanPositive.lo) = N3.frac (837042612783) 1099511627776 := root129_rdn_cert (837042612783 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((837042612785 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92110731740143494038059782340174038766443846284652934166048376870001434309359329427230912681694108742273087586950948014707431520628410549715184891022803470290053907873791 rfl
  have hInt17 : (152250844960544073184993657276436818352875814733889667492138629438157638227895519078837751729026734578613064230972186798344794949184153947130341775981920128566342831136617 : Int) * 1099511627776 ≤ (837042612785 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 107880967387300232273170862589295367445034345127035777642592654591438380766390135260156377504965440898110064928410845874466547593289514160146988944241196529709946092126208 rfl
  have hBridge18 : (rup q11EdgeS005G020082F00AtanPositive.hi) = N3.frac (837042612785) 1099511627776 := root129_rup_cert (837042612785 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G020082F00AtanValue.lo = N3.frac (837042612783) (1099511627776) := by simp only [q11EdgeS005G020082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G020082F00AtanValue.hi = N3.frac (837042612785) (1099511627776) := by simp only [q11EdgeS005G020082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (837042612783 : Int) * 1099511627776 = (837042612783 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G020082F00AtanPositive.lo) = q11EdgeS005G020082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (837042612785 : Int) * 1099511627776 = (837042612785 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G020082F00AtanPositive.hi) = q11EdgeS005G020082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G020082F00 : EV := ⟨⟨((27438589555 : Rat) / 549755813888), ((54877179113 : Rat) / 1099511627776)⟩, ⟨((565231505381 : Rat) / 2199023255552), ((565231505383 : Rat) / 2199023255552)⟩, ⟨((837042612783 : Rat) / 1099511627776), ((837042612785 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G020082F00AtU_exact : edge q11EdgeS005G020082F00U q11EdgeS005G020082Y = q11EdgeS005G020082F00 := by
  refine q11Edge082_exact q11EdgeS005G020082F00U q11EdgeS005G020082Y q11EdgeS005G020082F00LogArgument q11EdgeS005G020082F00AtanArgument q11EdgeS005G020082F00LogValue q11EdgeS005G020082F00AtanValue q11EdgeS005G020082F00
    q11EdgeS005G020082F00LogArgument_exact q11EdgeS005G020082F00AtanArgument_exact q11EdgeS005G020082F00LogValue_exact q11EdgeS005G020082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082F00U = N3.frac (21029269565529608395101) (23574241182188703245000) := by simp only [q11EdgeS005G020082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 23574241182188703245000 ≤ (21029269565529608395101 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G020082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082F00LogValue.lo = N3.frac (565231505381) (1099511627776) := by simp only [q11EdgeS005G020082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082F00LogValue.hi = N3.frac (565231505383) (1099511627776) := by simp only [q11EdgeS005G020082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (565231505381 : Int) * (2199023255552 : Int) = (565231505381 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.lo) = N3.frac (565231505381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (565231505383 : Int) * (2199023255552 : Int) = (565231505383 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.hi) = N3.frac (565231505383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082F00AtanValue.lo = N3.frac (837042612783) (1099511627776) := by simp only [q11EdgeS005G020082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082F00AtanValue.hi = N3.frac (837042612785) (1099511627776) := by simp only [q11EdgeS005G020082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((565231505381 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1633791750171 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.lo) - (1 : Rat)) = N3.frac (-1633791750171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (21029269565529608395101 : Int) * (-1633791750171 : Int) * (51840304591624631366617126666240000 : Int) = (-34357447128284363672352317252312271 : Int) * 23574241182188703245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.lo) - (1 : Rat))) = N3.frac (-34357447128284363672352317252312271) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (837042612783 : Int) * (40500237962206743255169630208 : Int) = (28863142843569891042593671875 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082F00AtanValue.lo) = N3.frac (28863142843569891042593671875) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-34357447128284363672352317252312271 : Int) * 40500237962206743255169630208 + (28863142843569891042593671875 : Int) * 51840304591624631366617126666240000) * (51840304591624631366617126666240000 : Int) = (2587375711485096862167582747687729 : Int) * 51840304591624631366617126666240000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F00AtanValue.lo)) = N3.frac (2587375711485096862167582747687729) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((565231505383 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1633791750169 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1633791750169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (21029269565529608395101 : Int) * (-1633791750169 : Int) * (51840304591624631366617126666240000 : Int) = (-34357447128242305133221258035522069 : Int) * 23574241182188703245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.hi) - (1 : Rat))) = N3.frac (-34357447128242305133221258035522069) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (837042612785 : Int) * (40500237962206743255169630208 : Int) = (28863142843638855614773828125 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082F00AtanValue.hi) = N3.frac (28863142843638855614773828125) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (51840304591624631366617126666240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-34357447128242305133221258035522069 : Int) * 40500237962206743255169630208 + (28863142843638855614773828125 : Int) * 51840304591624631366617126666240000) * (51840304591624631366617126666240000 : Int) = (2587375711615430053689241964477931 : Int) * 51840304591624631366617126666240000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F00AtanValue.hi)) = N3.frac (2587375711615430053689241964477931) (51840304591624631366617126666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (51840304591624631366617126666240000 : Nat) := by decide +kernel
  have hInt79 : (54877179110 : Int) * 51840304591624631366617126666240000 ≤ (2587375711485096862167582747687729 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2587375711485096862167582747687729 : Int) * 1099511627776 < ((54877179110 : Int)+1) * 51840304591624631366617126666240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F00AtanValue.lo))) = N3.frac (54877179110) 1099511627776 := root129_rdn_cert (54877179110 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (51840304591624631366617126666240000 : Nat) := by decide +kernel
  have hInt83 : ((54877179113 : Int)-1) * 51840304591624631366617126666240000 < (2587375711615430053689241964477931 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2587375711615430053689241964477931 : Int) * 1099511627776 ≤ (54877179113 : Int) * 51840304591624631366617126666240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F00AtanValue.hi))) = N3.frac (54877179113) 1099511627776 := root129_rup_cert (54877179113 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082F00.g.lo = N3.frac (27438589555) (549755813888) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (54877179110 : Int) * 549755813888 = (27438589555 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F00AtanValue.lo))) = q11EdgeS005G020082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082F00.g.hi = N3.frac (54877179113) (1099511627776) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (54877179113 : Int) * 1099511627776 = (54877179113 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082F00AtanValue.hi))) = q11EdgeS005G020082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082F00.l.lo = N3.frac (565231505381) (2199023255552) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (565231505381 : Int) * 2199023255552 = (565231505381 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.lo) = q11EdgeS005G020082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082F00.l.hi = N3.frac (565231505383) (2199023255552) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (565231505383 : Int) * 2199023255552 = (565231505383 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082F00LogValue.hi) = q11EdgeS005G020082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082F00.a.lo = N3.frac (837042612783) (1099511627776) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (837042612783 : Int) * 1099511627776 = (837042612783 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082F00AtanValue.lo = q11EdgeS005G020082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082F00.a.hi = N3.frac (837042612785) (1099511627776) := by simp only [q11EdgeS005G020082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (837042612785 : Int) * 1099511627776 = (837042612785 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082F00AtanValue.hi = q11EdgeS005G020082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082F00_exact : edge (q11EdgeS005G020082X + frequencyEdge 0) q11EdgeS005G020082Y = q11EdgeS005G020082F00 := by
  rw [q11EdgeS005G020082F00U_exact]
  exact q11EdgeS005G020082F00AtU_exact

end Li2Lean.P0.Q11Data
end
